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
/-- Fully split scalar CSR row 148546, above 1150757. -/
theorem row_148546 : ordinaryPi (FullData.A.row (148546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150757) := ⟨Elkies28.K28Z041.datum816.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148546 : Fin 149155) 1150757
    Elkies28.K28Z041.datum816.translatedRoot Elkies28.K28Z041.datum817.translatedRoot Elkies28.K28Z041.datum818.translatedRoot
    Elkies28.K28Z041.datum816.exponent Elkies28.K28Z041.datum817.exponent Elkies28.K28Z041.datum818.exponent
    Elkies28.K28Z041.datum816.root Elkies28.K28Z041.datum817.root Elkies28.K28Z041.datum818.root
    89233 89234 89235
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum816 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum816 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum816 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum817 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum817 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum817 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum818 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum818 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum818 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89235, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148546) =
      [(89233, 2), (89234, 2), (89235, 2)])

/-- Fully split scalar CSR row 148547, above 1150777. -/
theorem row_148547 : ordinaryPi (FullData.A.row (148547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150777) := ⟨Elkies28.K28Z041.datum821.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148547 : Fin 149155) 1150777
    Elkies28.K28Z041.datum821.translatedRoot Elkies28.K28Z041.datum822.translatedRoot Elkies28.K28Z041.datum823.translatedRoot
    Elkies28.K28Z041.datum821.exponent Elkies28.K28Z041.datum822.exponent Elkies28.K28Z041.datum823.exponent
    Elkies28.K28Z041.datum821.root Elkies28.K28Z041.datum822.root Elkies28.K28Z041.datum823.root
    89238 89239 89240
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum821 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum821 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum821 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum822 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum822 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum822 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum823 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum823 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum823 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89240, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148547) =
      [(89238, 2), (89239, 2), (89240, 2)])

/-- Fully split scalar CSR row 148548, above 1150939. -/
theorem row_148548 : ordinaryPi (FullData.A.row (148548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150939) := ⟨Elkies28.K28Z041.datum831.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148548 : Fin 149155) 1150939
    Elkies28.K28Z041.datum831.translatedRoot Elkies28.K28Z041.datum832.translatedRoot Elkies28.K28Z041.datum833.translatedRoot
    Elkies28.K28Z041.datum831.exponent Elkies28.K28Z041.datum832.exponent Elkies28.K28Z041.datum833.exponent
    Elkies28.K28Z041.datum831.root Elkies28.K28Z041.datum832.root Elkies28.K28Z041.datum833.root
    89248 89249 89250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum831 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum831 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum831 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum832 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum832 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum832 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum833 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum833 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum833 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148548) =
      [(89248, 2), (89249, 2), (89250, 2)])

/-- Fully split scalar CSR row 148549, above 1151021. -/
theorem row_148549 : ordinaryPi (FullData.A.row (148549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1151021) := ⟨Elkies28.K28Z041.datum838.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148549 : Fin 149155) 1151021
    Elkies28.K28Z041.datum838.translatedRoot Elkies28.K28Z041.datum839.translatedRoot Elkies28.K28Z041.datum840.translatedRoot
    Elkies28.K28Z041.datum838.exponent Elkies28.K28Z041.datum839.exponent Elkies28.K28Z041.datum840.exponent
    Elkies28.K28Z041.datum838.root Elkies28.K28Z041.datum839.root Elkies28.K28Z041.datum840.root
    89255 89256 89257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum838 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum838 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum838 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum839 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum839 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum839 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum840 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum840 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum840 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148549) =
      [(89255, 2), (89256, 2), (89257, 2)])

/-- Fully split scalar CSR row 148550, above 1151147. -/
theorem row_148550 : ordinaryPi (FullData.A.row (148550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1151147) := ⟨Elkies28.K28Z041.datum848.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148550 : Fin 149155) 1151147
    Elkies28.K28Z041.datum848.translatedRoot Elkies28.K28Z041.datum849.translatedRoot Elkies28.K28Z041.datum850.translatedRoot
    Elkies28.K28Z041.datum848.exponent Elkies28.K28Z041.datum849.exponent Elkies28.K28Z041.datum850.exponent
    Elkies28.K28Z041.datum848.root Elkies28.K28Z041.datum849.root Elkies28.K28Z041.datum850.root
    89265 89266 89267
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum848 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum848 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum848 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum849 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum849 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum849 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum850 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum850 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum850 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89267, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148550) =
      [(89265, 2), (89266, 2), (89267, 2)])

/-- Fully split scalar CSR row 148551, above 1151303. -/
theorem row_148551 : ordinaryPi (FullData.A.row (148551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1151303) := ⟨Elkies28.K28Z041.datum857.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148551 : Fin 149155) 1151303
    Elkies28.K28Z041.datum857.translatedRoot Elkies28.K28Z041.datum858.translatedRoot Elkies28.K28Z041.datum859.translatedRoot
    Elkies28.K28Z041.datum857.exponent Elkies28.K28Z041.datum858.exponent Elkies28.K28Z041.datum859.exponent
    Elkies28.K28Z041.datum857.root Elkies28.K28Z041.datum858.root Elkies28.K28Z041.datum859.root
    89274 89275 89276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum857 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum857 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum857 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum858 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum858 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum858 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum859 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum859 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum859 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148551) =
      [(89274, 2), (89275, 2), (89276, 2)])

/-- Fully split scalar CSR row 148552, above 1151363. -/
theorem row_148552 : ordinaryPi (FullData.A.row (148552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1151363) := ⟨Elkies28.K28Z041.datum862.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148552 : Fin 149155) 1151363
    Elkies28.K28Z041.datum862.translatedRoot Elkies28.K28Z041.datum863.translatedRoot Elkies28.K28Z041.datum864.translatedRoot
    Elkies28.K28Z041.datum862.exponent Elkies28.K28Z041.datum863.exponent Elkies28.K28Z041.datum864.exponent
    Elkies28.K28Z041.datum862.root Elkies28.K28Z041.datum863.root Elkies28.K28Z041.datum864.root
    89279 89280 89281
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum862 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum862 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum862 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum863 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum863 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum863 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum864 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum864 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum864 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89281, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148552) =
      [(89279, 2), (89280, 2), (89281, 2)])

/-- Fully split scalar CSR row 148553, above 1151441. -/
theorem row_148553 : ordinaryPi (FullData.A.row (148553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1151441) := ⟨Elkies28.K28Z041.datum871.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148553 : Fin 149155) 1151441
    Elkies28.K28Z041.datum871.translatedRoot Elkies28.K28Z041.datum872.translatedRoot Elkies28.K28Z041.datum873.translatedRoot
    Elkies28.K28Z041.datum871.exponent Elkies28.K28Z041.datum872.exponent Elkies28.K28Z041.datum873.exponent
    Elkies28.K28Z041.datum871.root Elkies28.K28Z041.datum872.root Elkies28.K28Z041.datum873.root
    89288 89289 89290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum871 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum871 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum871 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum872 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum872 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum872 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum873 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum873 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum873 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148553) =
      [(89288, 2), (89289, 2), (89290, 2)])

/-- Fully split scalar CSR row 148554, above 1151443. -/
theorem row_148554 : ordinaryPi (FullData.A.row (148554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1151443) := ⟨Elkies28.K28Z041.datum874.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148554 : Fin 149155) 1151443
    Elkies28.K28Z041.datum874.translatedRoot Elkies28.K28Z041.datum875.translatedRoot Elkies28.K28Z041.datum876.translatedRoot
    Elkies28.K28Z041.datum874.exponent Elkies28.K28Z041.datum875.exponent Elkies28.K28Z041.datum876.exponent
    Elkies28.K28Z041.datum874.root Elkies28.K28Z041.datum875.root Elkies28.K28Z041.datum876.root
    89291 89292 89293
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum874 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum874 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum874 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum875 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum875 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum875 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum876 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum876 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum876 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89293, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148554) =
      [(89291, 2), (89292, 2), (89293, 2)])

/-- Fully split scalar CSR row 148555, above 1151581. -/
theorem row_148555 : ordinaryPi (FullData.A.row (148555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1151581) := ⟨Elkies28.K28Z041.datum880.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148555 : Fin 149155) 1151581
    Elkies28.K28Z041.datum880.translatedRoot Elkies28.K28Z041.datum881.translatedRoot Elkies28.K28Z041.datum882.translatedRoot
    Elkies28.K28Z041.datum880.exponent Elkies28.K28Z041.datum881.exponent Elkies28.K28Z041.datum882.exponent
    Elkies28.K28Z041.datum880.root Elkies28.K28Z041.datum881.root Elkies28.K28Z041.datum882.root
    89297 89298 89299
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum880 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum880 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum880 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum881 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum881 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum881 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum882 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum882 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum882 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89299, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148555) =
      [(89297, 2), (89298, 2), (89299, 2)])

/-- Fully split scalar CSR row 148556, above 1151593. -/
theorem row_148556 : ordinaryPi (FullData.A.row (148556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1151593) := ⟨Elkies28.K28Z041.datum883.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148556 : Fin 149155) 1151593
    Elkies28.K28Z041.datum883.translatedRoot Elkies28.K28Z041.datum884.translatedRoot Elkies28.K28Z041.datum885.translatedRoot
    Elkies28.K28Z041.datum883.exponent Elkies28.K28Z041.datum884.exponent Elkies28.K28Z041.datum885.exponent
    Elkies28.K28Z041.datum883.root Elkies28.K28Z041.datum884.root Elkies28.K28Z041.datum885.root
    89300 89301 89302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum883 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum883 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum883 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum884 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum884 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum884 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum885 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum885 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum885 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148556) =
      [(89300, 2), (89301, 2), (89302, 2)])

/-- Fully split scalar CSR row 148557, above 1151603. -/
theorem row_148557 : ordinaryPi (FullData.A.row (148557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1151603) := ⟨Elkies28.K28Z041.datum887.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148557 : Fin 149155) 1151603
    Elkies28.K28Z041.datum887.translatedRoot Elkies28.K28Z041.datum888.translatedRoot Elkies28.K28Z041.datum889.translatedRoot
    Elkies28.K28Z041.datum887.exponent Elkies28.K28Z041.datum888.exponent Elkies28.K28Z041.datum889.exponent
    Elkies28.K28Z041.datum887.root Elkies28.K28Z041.datum888.root Elkies28.K28Z041.datum889.root
    89304 89305 89306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum887 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum887 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum887 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum888 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum888 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum888 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum889 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum889 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum889 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148557) =
      [(89304, 2), (89305, 2), (89306, 2)])

/-- Fully split scalar CSR row 148558, above 1151629. -/
theorem row_148558 : ordinaryPi (FullData.A.row (148558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1151629) := ⟨Elkies28.K28Z041.datum891.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148558 : Fin 149155) 1151629
    Elkies28.K28Z041.datum891.translatedRoot Elkies28.K28Z041.datum892.translatedRoot Elkies28.K28Z041.datum893.translatedRoot
    Elkies28.K28Z041.datum891.exponent Elkies28.K28Z041.datum892.exponent Elkies28.K28Z041.datum893.exponent
    Elkies28.K28Z041.datum891.root Elkies28.K28Z041.datum892.root Elkies28.K28Z041.datum893.root
    89308 89309 89310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum891 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum891 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum891 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum892 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum892 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum892 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum893 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum893 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum893 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148558) =
      [(89308, 2), (89309, 2), (89310, 2)])

/-- Fully split scalar CSR row 148559, above 1151747. -/
theorem row_148559 : ordinaryPi (FullData.A.row (148559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1151747) := ⟨Elkies28.K28Z041.datum904.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148559 : Fin 149155) 1151747
    Elkies28.K28Z041.datum904.translatedRoot Elkies28.K28Z041.datum905.translatedRoot Elkies28.K28Z041.datum906.translatedRoot
    Elkies28.K28Z041.datum904.exponent Elkies28.K28Z041.datum905.exponent Elkies28.K28Z041.datum906.exponent
    Elkies28.K28Z041.datum904.root Elkies28.K28Z041.datum905.root Elkies28.K28Z041.datum906.root
    89321 89322 89323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum904 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum904 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum904 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum905 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum905 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum905 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum906 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum906 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum906 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148559) =
      [(89321, 2), (89322, 2), (89323, 2)])

/-- Fully split scalar CSR row 148560, above 1151807. -/
theorem row_148560 : ordinaryPi (FullData.A.row (148560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1151807) := ⟨Elkies28.K28Z041.datum908.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148560 : Fin 149155) 1151807
    Elkies28.K28Z041.datum908.translatedRoot Elkies28.K28Z041.datum909.translatedRoot Elkies28.K28Z041.datum910.translatedRoot
    Elkies28.K28Z041.datum908.exponent Elkies28.K28Z041.datum909.exponent Elkies28.K28Z041.datum910.exponent
    Elkies28.K28Z041.datum908.root Elkies28.K28Z041.datum909.root Elkies28.K28Z041.datum910.root
    89325 89326 89327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum908 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum908 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum908 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum909 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum909 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum909 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum910 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum910 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum910 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148560) =
      [(89325, 2), (89326, 2), (89327, 2)])

/-- Fully split scalar CSR row 148561, above 1152037. -/
theorem row_148561 : ordinaryPi (FullData.A.row (148561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1152037) := ⟨Elkies28.K28Z041.datum919.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148561 : Fin 149155) 1152037
    Elkies28.K28Z041.datum919.translatedRoot Elkies28.K28Z041.datum920.translatedRoot Elkies28.K28Z041.datum921.translatedRoot
    Elkies28.K28Z041.datum919.exponent Elkies28.K28Z041.datum920.exponent Elkies28.K28Z041.datum921.exponent
    Elkies28.K28Z041.datum919.root Elkies28.K28Z041.datum920.root Elkies28.K28Z041.datum921.root
    89336 89337 89338
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum919 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum919 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum919 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum920 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum920 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum920 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum921 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum921 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum921 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89338, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148561) =
      [(89336, 2), (89337, 2), (89338, 2)])

/-- Fully split scalar CSR row 148562, above 1152091. -/
theorem row_148562 : ordinaryPi (FullData.A.row (148562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1152091) := ⟨Elkies28.K28Z041.datum925.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148562 : Fin 149155) 1152091
    Elkies28.K28Z041.datum925.translatedRoot Elkies28.K28Z041.datum926.translatedRoot Elkies28.K28Z041.datum927.translatedRoot
    Elkies28.K28Z041.datum925.exponent Elkies28.K28Z041.datum926.exponent Elkies28.K28Z041.datum927.exponent
    Elkies28.K28Z041.datum925.root Elkies28.K28Z041.datum926.root Elkies28.K28Z041.datum927.root
    89342 89343 89344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum925 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum925 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum925 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum926 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum926 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum926 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum927 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum927 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum927 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148562) =
      [(89342, 2), (89343, 2), (89344, 2)])

/-- Fully split scalar CSR row 148563, above 1152157. -/
theorem row_148563 : ordinaryPi (FullData.A.row (148563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1152157) := ⟨Elkies28.K28Z041.datum931.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148563 : Fin 149155) 1152157
    Elkies28.K28Z041.datum931.translatedRoot Elkies28.K28Z041.datum932.translatedRoot Elkies28.K28Z041.datum933.translatedRoot
    Elkies28.K28Z041.datum931.exponent Elkies28.K28Z041.datum932.exponent Elkies28.K28Z041.datum933.exponent
    Elkies28.K28Z041.datum931.root Elkies28.K28Z041.datum932.root Elkies28.K28Z041.datum933.root
    89348 89349 89350
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum931 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum931 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum931 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum932 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum932 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum932 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum933 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum933 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum933 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89350, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148563) =
      [(89348, 2), (89349, 2), (89350, 2)])

/-- Fully split scalar CSR row 148564, above 1152509. -/
theorem row_148564 : ordinaryPi (FullData.A.row (148564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1152509) := ⟨Elkies28.K28Z041.datum948.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148564 : Fin 149155) 1152509
    Elkies28.K28Z041.datum948.translatedRoot Elkies28.K28Z041.datum949.translatedRoot Elkies28.K28Z041.datum950.translatedRoot
    Elkies28.K28Z041.datum948.exponent Elkies28.K28Z041.datum949.exponent Elkies28.K28Z041.datum950.exponent
    Elkies28.K28Z041.datum948.root Elkies28.K28Z041.datum949.root Elkies28.K28Z041.datum950.root
    89365 89366 89367
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum948 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum948 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum948 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum949 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum949 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum949 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum950 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum950 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum950 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89367, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148564) =
      [(89365, 2), (89366, 2), (89367, 2)])

/-- Fully split scalar CSR row 148565, above 1152523. -/
theorem row_148565 : ordinaryPi (FullData.A.row (148565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1152523) := ⟨Elkies28.K28Z041.datum951.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148565 : Fin 149155) 1152523
    Elkies28.K28Z041.datum951.translatedRoot Elkies28.K28Z041.datum952.translatedRoot Elkies28.K28Z041.datum953.translatedRoot
    Elkies28.K28Z041.datum951.exponent Elkies28.K28Z041.datum952.exponent Elkies28.K28Z041.datum953.exponent
    Elkies28.K28Z041.datum951.root Elkies28.K28Z041.datum952.root Elkies28.K28Z041.datum953.root
    89368 89369 89370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum951 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum951 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum951 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum952 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum952 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum952 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum953 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum953 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum953 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148565) =
      [(89368, 2), (89369, 2), (89370, 2)])

/-- Fully split scalar CSR row 148566, above 1152757. -/
theorem row_148566 : ordinaryPi (FullData.A.row (148566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1152757) := ⟨Elkies28.K28Z041.datum962.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148566 : Fin 149155) 1152757
    Elkies28.K28Z041.datum962.translatedRoot Elkies28.K28Z041.datum963.translatedRoot Elkies28.K28Z041.datum964.translatedRoot
    Elkies28.K28Z041.datum962.exponent Elkies28.K28Z041.datum963.exponent Elkies28.K28Z041.datum964.exponent
    Elkies28.K28Z041.datum962.root Elkies28.K28Z041.datum963.root Elkies28.K28Z041.datum964.root
    89379 89380 89381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum962 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum962 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum962 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum963 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum963 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum963 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum964 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum964 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum964 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148566) =
      [(89379, 2), (89380, 2), (89381, 2)])

/-- Fully split scalar CSR row 148567, above 1152763. -/
theorem row_148567 : ordinaryPi (FullData.A.row (148567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1152763) := ⟨Elkies28.K28Z041.datum965.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148567 : Fin 149155) 1152763
    Elkies28.K28Z041.datum965.translatedRoot Elkies28.K28Z041.datum966.translatedRoot Elkies28.K28Z041.datum967.translatedRoot
    Elkies28.K28Z041.datum965.exponent Elkies28.K28Z041.datum966.exponent Elkies28.K28Z041.datum967.exponent
    Elkies28.K28Z041.datum965.root Elkies28.K28Z041.datum966.root Elkies28.K28Z041.datum967.root
    89382 89383 89384
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum965 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum965 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum965 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum966 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum966 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum966 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum967 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum967 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum967 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89384, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148567) =
      [(89382, 2), (89383, 2), (89384, 2)])

/-- Fully split scalar CSR row 148568, above 1152887. -/
theorem row_148568 : ordinaryPi (FullData.A.row (148568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1152887) := ⟨Elkies28.K28Z041.datum973.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148568 : Fin 149155) 1152887
    Elkies28.K28Z041.datum973.translatedRoot Elkies28.K28Z041.datum974.translatedRoot Elkies28.K28Z041.datum975.translatedRoot
    Elkies28.K28Z041.datum973.exponent Elkies28.K28Z041.datum974.exponent Elkies28.K28Z041.datum975.exponent
    Elkies28.K28Z041.datum973.root Elkies28.K28Z041.datum974.root Elkies28.K28Z041.datum975.root
    89390 89391 89392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum973 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum973 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum973 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum974 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum974 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum974 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum975 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum975 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum975 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148568) =
      [(89390, 2), (89391, 2), (89392, 2)])

/-- Fully split scalar CSR row 148569, above 1152989. -/
theorem row_148569 : ordinaryPi (FullData.A.row (148569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1152989) := ⟨Elkies28.K28Z041.datum978.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148569 : Fin 149155) 1152989
    Elkies28.K28Z041.datum978.translatedRoot Elkies28.K28Z041.datum979.translatedRoot Elkies28.K28Z041.datum980.translatedRoot
    Elkies28.K28Z041.datum978.exponent Elkies28.K28Z041.datum979.exponent Elkies28.K28Z041.datum980.exponent
    Elkies28.K28Z041.datum978.root Elkies28.K28Z041.datum979.root Elkies28.K28Z041.datum980.root
    89395 89396 89397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum978 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum978 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum978 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum979 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum979 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum979 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum980 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum980 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum980 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148569) =
      [(89395, 2), (89396, 2), (89397, 2)])

/-- Fully split scalar CSR row 148570, above 1153211. -/
theorem row_148570 : ordinaryPi (FullData.A.row (148570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1153211) := ⟨Elkies28.K28Z041.datum988.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148570 : Fin 149155) 1153211
    Elkies28.K28Z041.datum988.translatedRoot Elkies28.K28Z041.datum989.translatedRoot Elkies28.K28Z041.datum990.translatedRoot
    Elkies28.K28Z041.datum988.exponent Elkies28.K28Z041.datum989.exponent Elkies28.K28Z041.datum990.exponent
    Elkies28.K28Z041.datum988.root Elkies28.K28Z041.datum989.root Elkies28.K28Z041.datum990.root
    89405 89406 89407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum988 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum988 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum988 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum989 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum989 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum989 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum990 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum990 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum990 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148570) =
      [(89405, 2), (89406, 2), (89407, 2)])

/-- Fully split scalar CSR row 148571, above 1153249. -/
theorem row_148571 : ordinaryPi (FullData.A.row (148571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1153249) := ⟨Elkies28.K28Z041.datum994.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148571 : Fin 149155) 1153249
    Elkies28.K28Z041.datum994.translatedRoot Elkies28.K28Z041.datum995.translatedRoot Elkies28.K28Z041.datum996.translatedRoot
    Elkies28.K28Z041.datum994.exponent Elkies28.K28Z041.datum995.exponent Elkies28.K28Z041.datum996.exponent
    Elkies28.K28Z041.datum994.root Elkies28.K28Z041.datum995.root Elkies28.K28Z041.datum996.root
    89411 89412 89413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum994 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum994 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum994 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum995 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum995 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum995 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum996 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum996 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum996 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148571) =
      [(89411, 2), (89412, 2), (89413, 2)])

/-- Fully split scalar CSR row 148572, above 1153421. -/
theorem row_148572 : ordinaryPi (FullData.A.row (148572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1153421) := ⟨Elkies28.K28Z042.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148572 : Fin 149155) 1153421
    Elkies28.K28Z042.datum005.translatedRoot Elkies28.K28Z042.datum006.translatedRoot Elkies28.K28Z042.datum007.translatedRoot
    Elkies28.K28Z042.datum005.exponent Elkies28.K28Z042.datum006.exponent Elkies28.K28Z042.datum007.exponent
    Elkies28.K28Z042.datum005.root Elkies28.K28Z042.datum006.root Elkies28.K28Z042.datum007.root
    89422 89423 89424
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum005 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum005 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum005 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum006 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum006 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum006 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum007 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum007 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum007 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89424, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148572) =
      [(89422, 2), (89423, 2), (89424, 2)])

/-- Fully split scalar CSR row 148573, above 1153429. -/
theorem row_148573 : ordinaryPi (FullData.A.row (148573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1153429) := ⟨Elkies28.K28Z042.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148573 : Fin 149155) 1153429
    Elkies28.K28Z042.datum008.translatedRoot Elkies28.K28Z042.datum009.translatedRoot Elkies28.K28Z042.datum010.translatedRoot
    Elkies28.K28Z042.datum008.exponent Elkies28.K28Z042.datum009.exponent Elkies28.K28Z042.datum010.exponent
    Elkies28.K28Z042.datum008.root Elkies28.K28Z042.datum009.root Elkies28.K28Z042.datum010.root
    89425 89426 89427
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum008 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum008 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum008 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum009 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum009 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum009 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum010 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum010 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum010 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89427, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148573) =
      [(89425, 2), (89426, 2), (89427, 2)])

/-- Fully split scalar CSR row 148574, above 1153441. -/
theorem row_148574 : ordinaryPi (FullData.A.row (148574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1153441) := ⟨Elkies28.K28Z042.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148574 : Fin 149155) 1153441
    Elkies28.K28Z042.datum011.translatedRoot Elkies28.K28Z042.datum012.translatedRoot Elkies28.K28Z042.datum013.translatedRoot
    Elkies28.K28Z042.datum011.exponent Elkies28.K28Z042.datum012.exponent Elkies28.K28Z042.datum013.exponent
    Elkies28.K28Z042.datum011.root Elkies28.K28Z042.datum012.root Elkies28.K28Z042.datum013.root
    89428 89429 89430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum011 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum011 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum011 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum012 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum012 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum012 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum013 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum013 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum013 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148574) =
      [(89428, 2), (89429, 2), (89430, 2)])

/-- Fully split scalar CSR row 148575, above 1153459. -/
theorem row_148575 : ordinaryPi (FullData.A.row (148575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1153459) := ⟨Elkies28.K28Z042.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148575 : Fin 149155) 1153459
    Elkies28.K28Z042.datum014.translatedRoot Elkies28.K28Z042.datum015.translatedRoot Elkies28.K28Z042.datum016.translatedRoot
    Elkies28.K28Z042.datum014.exponent Elkies28.K28Z042.datum015.exponent Elkies28.K28Z042.datum016.exponent
    Elkies28.K28Z042.datum014.root Elkies28.K28Z042.datum015.root Elkies28.K28Z042.datum016.root
    89431 89432 89433
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum014 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum014 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum014 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum015 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum015 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum015 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum016 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum016 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum016 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89433, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148575) =
      [(89431, 2), (89432, 2), (89433, 2)])

/-- Fully split scalar CSR row 148576, above 1153483. -/
theorem row_148576 : ordinaryPi (FullData.A.row (148576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1153483) := ⟨Elkies28.K28Z042.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148576 : Fin 149155) 1153483
    Elkies28.K28Z042.datum018.translatedRoot Elkies28.K28Z042.datum019.translatedRoot Elkies28.K28Z042.datum020.translatedRoot
    Elkies28.K28Z042.datum018.exponent Elkies28.K28Z042.datum019.exponent Elkies28.K28Z042.datum020.exponent
    Elkies28.K28Z042.datum018.root Elkies28.K28Z042.datum019.root Elkies28.K28Z042.datum020.root
    89435 89436 89437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum018 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum018 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum018 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum019 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum019 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum019 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum020 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum020 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum020 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148576) =
      [(89435, 2), (89436, 2), (89437, 2)])

/-- Fully split scalar CSR row 148577, above 1153553. -/
theorem row_148577 : ordinaryPi (FullData.A.row (148577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1153553) := ⟨Elkies28.K28Z042.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148577 : Fin 149155) 1153553
    Elkies28.K28Z042.datum023.translatedRoot Elkies28.K28Z042.datum024.translatedRoot Elkies28.K28Z042.datum025.translatedRoot
    Elkies28.K28Z042.datum023.exponent Elkies28.K28Z042.datum024.exponent Elkies28.K28Z042.datum025.exponent
    Elkies28.K28Z042.datum023.root Elkies28.K28Z042.datum024.root Elkies28.K28Z042.datum025.root
    89440 89441 89442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum023 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum023 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum023 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum024 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum024 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum024 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum025 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum025 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum025 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148577) =
      [(89440, 2), (89441, 2), (89442, 2)])

/-- Fully split scalar CSR row 148578, above 1153573. -/
theorem row_148578 : ordinaryPi (FullData.A.row (148578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1153573) := ⟨Elkies28.K28Z042.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148578 : Fin 149155) 1153573
    Elkies28.K28Z042.datum026.translatedRoot Elkies28.K28Z042.datum027.translatedRoot Elkies28.K28Z042.datum028.translatedRoot
    Elkies28.K28Z042.datum026.exponent Elkies28.K28Z042.datum027.exponent Elkies28.K28Z042.datum028.exponent
    Elkies28.K28Z042.datum026.root Elkies28.K28Z042.datum027.root Elkies28.K28Z042.datum028.root
    89443 89444 89445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum026 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum026 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum026 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum027 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum027 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum027 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum028 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum028 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum028 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148578) =
      [(89443, 2), (89444, 2), (89445, 2)])

/-- Fully split scalar CSR row 148579, above 1153577. -/
theorem row_148579 : ordinaryPi (FullData.A.row (148579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1153577) := ⟨Elkies28.K28Z042.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148579 : Fin 149155) 1153577
    Elkies28.K28Z042.datum029.translatedRoot Elkies28.K28Z042.datum030.translatedRoot Elkies28.K28Z042.datum031.translatedRoot
    Elkies28.K28Z042.datum029.exponent Elkies28.K28Z042.datum030.exponent Elkies28.K28Z042.datum031.exponent
    Elkies28.K28Z042.datum029.root Elkies28.K28Z042.datum030.root Elkies28.K28Z042.datum031.root
    89446 89447 89448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum029 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum029 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum029 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum030 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum030 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum030 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum031 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum031 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum031 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148579) =
      [(89446, 2), (89447, 2), (89448, 2)])

/-- Fully split scalar CSR row 148580, above 1153613. -/
theorem row_148580 : ordinaryPi (FullData.A.row (148580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1153613) := ⟨Elkies28.K28Z042.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148580 : Fin 149155) 1153613
    Elkies28.K28Z042.datum032.translatedRoot Elkies28.K28Z042.datum033.translatedRoot Elkies28.K28Z042.datum034.translatedRoot
    Elkies28.K28Z042.datum032.exponent Elkies28.K28Z042.datum033.exponent Elkies28.K28Z042.datum034.exponent
    Elkies28.K28Z042.datum032.root Elkies28.K28Z042.datum033.root Elkies28.K28Z042.datum034.root
    89449 89450 89451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum032 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum032 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum032 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum033 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum033 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum033 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum034 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum034 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum034 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148580) =
      [(89449, 2), (89450, 2), (89451, 2)])

/-- Fully split scalar CSR row 148581, above 1153643. -/
theorem row_148581 : ordinaryPi (FullData.A.row (148581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1153643) := ⟨Elkies28.K28Z042.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148581 : Fin 149155) 1153643
    Elkies28.K28Z042.datum036.translatedRoot Elkies28.K28Z042.datum037.translatedRoot Elkies28.K28Z042.datum038.translatedRoot
    Elkies28.K28Z042.datum036.exponent Elkies28.K28Z042.datum037.exponent Elkies28.K28Z042.datum038.exponent
    Elkies28.K28Z042.datum036.root Elkies28.K28Z042.datum037.root Elkies28.K28Z042.datum038.root
    89453 89454 89455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum036 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum036 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum036 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum037 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum037 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum037 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum038 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum038 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum038 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148581) =
      [(89453, 2), (89454, 2), (89455, 2)])

/-- Fully split scalar CSR row 148582, above 1153973. -/
theorem row_148582 : ordinaryPi (FullData.A.row (148582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1153973) := ⟨Elkies28.K28Z042.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148582 : Fin 149155) 1153973
    Elkies28.K28Z042.datum050.translatedRoot Elkies28.K28Z042.datum051.translatedRoot Elkies28.K28Z042.datum052.translatedRoot
    Elkies28.K28Z042.datum050.exponent Elkies28.K28Z042.datum051.exponent Elkies28.K28Z042.datum052.exponent
    Elkies28.K28Z042.datum050.root Elkies28.K28Z042.datum051.root Elkies28.K28Z042.datum052.root
    89467 89468 89469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum050 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum050 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum050 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum051 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum051 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum051 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum052 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum052 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum052 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148582) =
      [(89467, 2), (89468, 2), (89469, 2)])

/-- Fully split scalar CSR row 148583, above 1154039. -/
theorem row_148583 : ordinaryPi (FullData.A.row (148583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1154039) := ⟨Elkies28.K28Z042.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148583 : Fin 149155) 1154039
    Elkies28.K28Z042.datum055.translatedRoot Elkies28.K28Z042.datum056.translatedRoot Elkies28.K28Z042.datum057.translatedRoot
    Elkies28.K28Z042.datum055.exponent Elkies28.K28Z042.datum056.exponent Elkies28.K28Z042.datum057.exponent
    Elkies28.K28Z042.datum055.root Elkies28.K28Z042.datum056.root Elkies28.K28Z042.datum057.root
    89472 89473 89474
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum055 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum055 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum055 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum056 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum056 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum056 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum057 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum057 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum057 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89474, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148583) =
      [(89472, 2), (89473, 2), (89474, 2)])

/-- Fully split scalar CSR row 148584, above 1154159. -/
theorem row_148584 : ordinaryPi (FullData.A.row (148584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1154159) := ⟨Elkies28.K28Z042.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148584 : Fin 149155) 1154159
    Elkies28.K28Z042.datum062.translatedRoot Elkies28.K28Z042.datum063.translatedRoot Elkies28.K28Z042.datum064.translatedRoot
    Elkies28.K28Z042.datum062.exponent Elkies28.K28Z042.datum063.exponent Elkies28.K28Z042.datum064.exponent
    Elkies28.K28Z042.datum062.root Elkies28.K28Z042.datum063.root Elkies28.K28Z042.datum064.root
    89479 89480 89481
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum062 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum062 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum062 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum063 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum063 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum063 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum064 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum064 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum064 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89481, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148584) =
      [(89479, 2), (89480, 2), (89481, 2)])

/-- Fully split scalar CSR row 148585, above 1154233. -/
theorem row_148585 : ordinaryPi (FullData.A.row (148585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1154233) := ⟨Elkies28.K28Z042.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148585 : Fin 149155) 1154233
    Elkies28.K28Z042.datum070.translatedRoot Elkies28.K28Z042.datum071.translatedRoot Elkies28.K28Z042.datum072.translatedRoot
    Elkies28.K28Z042.datum070.exponent Elkies28.K28Z042.datum071.exponent Elkies28.K28Z042.datum072.exponent
    Elkies28.K28Z042.datum070.root Elkies28.K28Z042.datum071.root Elkies28.K28Z042.datum072.root
    89487 89488 89489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum070 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum070 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum070 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum071 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum071 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum071 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum072 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum072 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum072 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148585) =
      [(89487, 2), (89488, 2), (89489, 2)])

/-- Fully split scalar CSR row 148586, above 1154323. -/
theorem row_148586 : ordinaryPi (FullData.A.row (148586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1154323) := ⟨Elkies28.K28Z042.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148586 : Fin 149155) 1154323
    Elkies28.K28Z042.datum078.translatedRoot Elkies28.K28Z042.datum079.translatedRoot Elkies28.K28Z042.datum080.translatedRoot
    Elkies28.K28Z042.datum078.exponent Elkies28.K28Z042.datum079.exponent Elkies28.K28Z042.datum080.exponent
    Elkies28.K28Z042.datum078.root Elkies28.K28Z042.datum079.root Elkies28.K28Z042.datum080.root
    89495 89496 89497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum078 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum078 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum078 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum079 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum079 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum079 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum080 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum080 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum080 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148586) =
      [(89495, 2), (89496, 2), (89497, 2)])

/-- Fully split scalar CSR row 148587, above 1154369. -/
theorem row_148587 : ordinaryPi (FullData.A.row (148587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1154369) := ⟨Elkies28.K28Z042.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148587 : Fin 149155) 1154369
    Elkies28.K28Z042.datum083.translatedRoot Elkies28.K28Z042.datum084.translatedRoot Elkies28.K28Z042.datum085.translatedRoot
    Elkies28.K28Z042.datum083.exponent Elkies28.K28Z042.datum084.exponent Elkies28.K28Z042.datum085.exponent
    Elkies28.K28Z042.datum083.root Elkies28.K28Z042.datum084.root Elkies28.K28Z042.datum085.root
    89500 89501 89502
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum083 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum083 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum083 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum084 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum084 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum084 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum085 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum085 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum085 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89502, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148587) =
      [(89500, 2), (89501, 2), (89502, 2)])

/-- Fully split scalar CSR row 148588, above 1154467. -/
theorem row_148588 : ordinaryPi (FullData.A.row (148588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1154467) := ⟨Elkies28.K28Z042.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148588 : Fin 149155) 1154467
    Elkies28.K28Z042.datum089.translatedRoot Elkies28.K28Z042.datum090.translatedRoot Elkies28.K28Z042.datum091.translatedRoot
    Elkies28.K28Z042.datum089.exponent Elkies28.K28Z042.datum090.exponent Elkies28.K28Z042.datum091.exponent
    Elkies28.K28Z042.datum089.root Elkies28.K28Z042.datum090.root Elkies28.K28Z042.datum091.root
    89506 89507 89508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum089 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum089 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum089 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum090 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum090 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum090 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum091 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum091 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum091 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148588) =
      [(89506, 2), (89507, 2), (89508, 2)])

/-- Fully split scalar CSR row 148589, above 1154473. -/
theorem row_148589 : ordinaryPi (FullData.A.row (148589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1154473) := ⟨Elkies28.K28Z042.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148589 : Fin 149155) 1154473
    Elkies28.K28Z042.datum092.translatedRoot Elkies28.K28Z042.datum093.translatedRoot Elkies28.K28Z042.datum094.translatedRoot
    Elkies28.K28Z042.datum092.exponent Elkies28.K28Z042.datum093.exponent Elkies28.K28Z042.datum094.exponent
    Elkies28.K28Z042.datum092.root Elkies28.K28Z042.datum093.root Elkies28.K28Z042.datum094.root
    89509 89510 89511
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum092 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum092 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum092 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum093 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum093 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum093 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum094 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum094 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum094 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89511, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148589) =
      [(89509, 2), (89510, 2), (89511, 2)])

/-- Fully split scalar CSR row 148590, above 1154539. -/
theorem row_148590 : ordinaryPi (FullData.A.row (148590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1154539) := ⟨Elkies28.K28Z042.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148590 : Fin 149155) 1154539
    Elkies28.K28Z042.datum097.translatedRoot Elkies28.K28Z042.datum098.translatedRoot Elkies28.K28Z042.datum099.translatedRoot
    Elkies28.K28Z042.datum097.exponent Elkies28.K28Z042.datum098.exponent Elkies28.K28Z042.datum099.exponent
    Elkies28.K28Z042.datum097.root Elkies28.K28Z042.datum098.root Elkies28.K28Z042.datum099.root
    89514 89515 89516
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum097 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum097 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum097 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum098 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum098 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum098 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum099 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum099 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum099 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89516, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148590) =
      [(89514, 2), (89515, 2), (89516, 2)])

/-- Fully split scalar CSR row 148591, above 1154567. -/
theorem row_148591 : ordinaryPi (FullData.A.row (148591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1154567) := ⟨Elkies28.K28Z042.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148591 : Fin 149155) 1154567
    Elkies28.K28Z042.datum103.translatedRoot Elkies28.K28Z042.datum104.translatedRoot Elkies28.K28Z042.datum105.translatedRoot
    Elkies28.K28Z042.datum103.exponent Elkies28.K28Z042.datum104.exponent Elkies28.K28Z042.datum105.exponent
    Elkies28.K28Z042.datum103.root Elkies28.K28Z042.datum104.root Elkies28.K28Z042.datum105.root
    89520 89521 89522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum103 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum103 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum103 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum104 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum104 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum104 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum105 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum105 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum105 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148591) =
      [(89520, 2), (89521, 2), (89522, 2)])

/-- Fully split scalar CSR row 148592, above 1154579. -/
theorem row_148592 : ordinaryPi (FullData.A.row (148592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1154579) := ⟨Elkies28.K28Z042.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148592 : Fin 149155) 1154579
    Elkies28.K28Z042.datum106.translatedRoot Elkies28.K28Z042.datum107.translatedRoot Elkies28.K28Z042.datum108.translatedRoot
    Elkies28.K28Z042.datum106.exponent Elkies28.K28Z042.datum107.exponent Elkies28.K28Z042.datum108.exponent
    Elkies28.K28Z042.datum106.root Elkies28.K28Z042.datum107.root Elkies28.K28Z042.datum108.root
    89523 89524 89525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum106 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum106 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum106 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum107 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum107 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum107 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum108 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum108 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum108 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148592) =
      [(89523, 2), (89524, 2), (89525, 2)])

/-- Fully split scalar CSR row 148593, above 1154581. -/
theorem row_148593 : ordinaryPi (FullData.A.row (148593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1154581) := ⟨Elkies28.K28Z042.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148593 : Fin 149155) 1154581
    Elkies28.K28Z042.datum109.translatedRoot Elkies28.K28Z042.datum110.translatedRoot Elkies28.K28Z042.datum111.translatedRoot
    Elkies28.K28Z042.datum109.exponent Elkies28.K28Z042.datum110.exponent Elkies28.K28Z042.datum111.exponent
    Elkies28.K28Z042.datum109.root Elkies28.K28Z042.datum110.root Elkies28.K28Z042.datum111.root
    89526 89527 89528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum109 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum109 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum109 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum110 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum110 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum110 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum111 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum111 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum111 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148593) =
      [(89526, 2), (89527, 2), (89528, 2)])

/-- Fully split scalar CSR row 148594, above 1154603. -/
theorem row_148594 : ordinaryPi (FullData.A.row (148594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1154603) := ⟨Elkies28.K28Z042.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148594 : Fin 149155) 1154603
    Elkies28.K28Z042.datum112.translatedRoot Elkies28.K28Z042.datum113.translatedRoot Elkies28.K28Z042.datum114.translatedRoot
    Elkies28.K28Z042.datum112.exponent Elkies28.K28Z042.datum113.exponent Elkies28.K28Z042.datum114.exponent
    Elkies28.K28Z042.datum112.root Elkies28.K28Z042.datum113.root Elkies28.K28Z042.datum114.root
    89529 89530 89531
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum112 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum112 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum112 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum113 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum113 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum113 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum114 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum114 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum114 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89531, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148594) =
      [(89529, 2), (89530, 2), (89531, 2)])

/-- Fully split scalar CSR row 148595, above 1154849. -/
theorem row_148595 : ordinaryPi (FullData.A.row (148595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1154849) := ⟨Elkies28.K28Z042.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148595 : Fin 149155) 1154849
    Elkies28.K28Z042.datum122.translatedRoot Elkies28.K28Z042.datum123.translatedRoot Elkies28.K28Z042.datum124.translatedRoot
    Elkies28.K28Z042.datum122.exponent Elkies28.K28Z042.datum123.exponent Elkies28.K28Z042.datum124.exponent
    Elkies28.K28Z042.datum122.root Elkies28.K28Z042.datum123.root Elkies28.K28Z042.datum124.root
    89539 89540 89541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum122 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum122 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum122 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum123 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum123 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum123 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum124 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum124 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum124 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148595) =
      [(89539, 2), (89540, 2), (89541, 2)])

/-- Fully split scalar CSR row 148596, above 1154927. -/
theorem row_148596 : ordinaryPi (FullData.A.row (148596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1154927) := ⟨Elkies28.K28Z042.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148596 : Fin 149155) 1154927
    Elkies28.K28Z042.datum129.translatedRoot Elkies28.K28Z042.datum130.translatedRoot Elkies28.K28Z042.datum131.translatedRoot
    Elkies28.K28Z042.datum129.exponent Elkies28.K28Z042.datum130.exponent Elkies28.K28Z042.datum131.exponent
    Elkies28.K28Z042.datum129.root Elkies28.K28Z042.datum130.root Elkies28.K28Z042.datum131.root
    89546 89547 89548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum129 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum129 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum129 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum130 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum130 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum130 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum131 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum131 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum131 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148596) =
      [(89546, 2), (89547, 2), (89548, 2)])

/-- Fully split scalar CSR row 148597, above 1155053. -/
theorem row_148597 : ordinaryPi (FullData.A.row (148597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155053) := ⟨Elkies28.K28Z042.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148597 : Fin 149155) 1155053
    Elkies28.K28Z042.datum138.translatedRoot Elkies28.K28Z042.datum139.translatedRoot Elkies28.K28Z042.datum140.translatedRoot
    Elkies28.K28Z042.datum138.exponent Elkies28.K28Z042.datum139.exponent Elkies28.K28Z042.datum140.exponent
    Elkies28.K28Z042.datum138.root Elkies28.K28Z042.datum139.root Elkies28.K28Z042.datum140.root
    89555 89556 89557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum138 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum138 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum138 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum139 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum139 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum139 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum140 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum140 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum140 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148597) =
      [(89555, 2), (89556, 2), (89557, 2)])

/-- Fully split scalar CSR row 148598, above 1155101. -/
theorem row_148598 : ordinaryPi (FullData.A.row (148598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155101) := ⟨Elkies28.K28Z042.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148598 : Fin 149155) 1155101
    Elkies28.K28Z042.datum143.translatedRoot Elkies28.K28Z042.datum144.translatedRoot Elkies28.K28Z042.datum145.translatedRoot
    Elkies28.K28Z042.datum143.exponent Elkies28.K28Z042.datum144.exponent Elkies28.K28Z042.datum145.exponent
    Elkies28.K28Z042.datum143.root Elkies28.K28Z042.datum144.root Elkies28.K28Z042.datum145.root
    89560 89561 89562
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum143 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum143 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum143 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum144 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum144 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum144 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum145 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum145 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum145 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89562, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148598) =
      [(89560, 2), (89561, 2), (89562, 2)])

/-- Fully split scalar CSR row 148599, above 1155107. -/
theorem row_148599 : ordinaryPi (FullData.A.row (148599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155107) := ⟨Elkies28.K28Z042.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148599 : Fin 149155) 1155107
    Elkies28.K28Z042.datum146.translatedRoot Elkies28.K28Z042.datum147.translatedRoot Elkies28.K28Z042.datum148.translatedRoot
    Elkies28.K28Z042.datum146.exponent Elkies28.K28Z042.datum147.exponent Elkies28.K28Z042.datum148.exponent
    Elkies28.K28Z042.datum146.root Elkies28.K28Z042.datum147.root Elkies28.K28Z042.datum148.root
    89563 89564 89565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum146 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum146 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum146 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum147 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum147 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum147 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum148 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum148 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum148 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148599) =
      [(89563, 2), (89564, 2), (89565, 2)])

/-- Fully split scalar CSR row 148600, above 1155239. -/
theorem row_148600 : ordinaryPi (FullData.A.row (148600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155239) := ⟨Elkies28.K28Z042.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148600 : Fin 149155) 1155239
    Elkies28.K28Z042.datum154.translatedRoot Elkies28.K28Z042.datum155.translatedRoot Elkies28.K28Z042.datum156.translatedRoot
    Elkies28.K28Z042.datum154.exponent Elkies28.K28Z042.datum155.exponent Elkies28.K28Z042.datum156.exponent
    Elkies28.K28Z042.datum154.root Elkies28.K28Z042.datum155.root Elkies28.K28Z042.datum156.root
    89571 89572 89573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum154 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum154 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum154 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum155 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum155 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum155 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum156 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum156 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum156 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148600) =
      [(89571, 2), (89572, 2), (89573, 2)])

/-- Fully split scalar CSR row 148601, above 1155293. -/
theorem row_148601 : ordinaryPi (FullData.A.row (148601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155293) := ⟨Elkies28.K28Z042.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148601 : Fin 149155) 1155293
    Elkies28.K28Z042.datum157.translatedRoot Elkies28.K28Z042.datum158.translatedRoot Elkies28.K28Z042.datum159.translatedRoot
    Elkies28.K28Z042.datum157.exponent Elkies28.K28Z042.datum158.exponent Elkies28.K28Z042.datum159.exponent
    Elkies28.K28Z042.datum157.root Elkies28.K28Z042.datum158.root Elkies28.K28Z042.datum159.root
    89574 89575 89576
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum157 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum157 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum157 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum158 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum158 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum158 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum159 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum159 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum159 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89576, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148601) =
      [(89574, 2), (89575, 2), (89576, 2)])

/-- Fully split scalar CSR row 148602, above 1155311. -/
theorem row_148602 : ordinaryPi (FullData.A.row (148602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155311) := ⟨Elkies28.K28Z042.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148602 : Fin 149155) 1155311
    Elkies28.K28Z042.datum160.translatedRoot Elkies28.K28Z042.datum161.translatedRoot Elkies28.K28Z042.datum162.translatedRoot
    Elkies28.K28Z042.datum160.exponent Elkies28.K28Z042.datum161.exponent Elkies28.K28Z042.datum162.exponent
    Elkies28.K28Z042.datum160.root Elkies28.K28Z042.datum161.root Elkies28.K28Z042.datum162.root
    89577 89578 89579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum160 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum160 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum160 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum161 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum161 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum161 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum162 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum162 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum162 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148602) =
      [(89577, 2), (89578, 2), (89579, 2)])

/-- Fully split scalar CSR row 148603, above 1155379. -/
theorem row_148603 : ordinaryPi (FullData.A.row (148603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155379) := ⟨Elkies28.K28Z042.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148603 : Fin 149155) 1155379
    Elkies28.K28Z042.datum164.translatedRoot Elkies28.K28Z042.datum165.translatedRoot Elkies28.K28Z042.datum166.translatedRoot
    Elkies28.K28Z042.datum164.exponent Elkies28.K28Z042.datum165.exponent Elkies28.K28Z042.datum166.exponent
    Elkies28.K28Z042.datum164.root Elkies28.K28Z042.datum165.root Elkies28.K28Z042.datum166.root
    89581 89582 89583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum164 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum164 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum164 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum165 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum165 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum165 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum166 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum166 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum166 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148603) =
      [(89581, 2), (89582, 2), (89583, 2)])

/-- Fully split scalar CSR row 148604, above 1155431. -/
theorem row_148604 : ordinaryPi (FullData.A.row (148604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155431) := ⟨Elkies28.K28Z042.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148604 : Fin 149155) 1155431
    Elkies28.K28Z042.datum168.translatedRoot Elkies28.K28Z042.datum169.translatedRoot Elkies28.K28Z042.datum170.translatedRoot
    Elkies28.K28Z042.datum168.exponent Elkies28.K28Z042.datum169.exponent Elkies28.K28Z042.datum170.exponent
    Elkies28.K28Z042.datum168.root Elkies28.K28Z042.datum169.root Elkies28.K28Z042.datum170.root
    89585 89586 89587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum168 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum168 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum168 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum169 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum169 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum169 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum170 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum170 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum170 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148604) =
      [(89585, 2), (89586, 2), (89587, 2)])

/-- Fully split scalar CSR row 148605, above 1155527. -/
theorem row_148605 : ordinaryPi (FullData.A.row (148605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155527) := ⟨Elkies28.K28Z042.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148605 : Fin 149155) 1155527
    Elkies28.K28Z042.datum174.translatedRoot Elkies28.K28Z042.datum175.translatedRoot Elkies28.K28Z042.datum176.translatedRoot
    Elkies28.K28Z042.datum174.exponent Elkies28.K28Z042.datum175.exponent Elkies28.K28Z042.datum176.exponent
    Elkies28.K28Z042.datum174.root Elkies28.K28Z042.datum175.root Elkies28.K28Z042.datum176.root
    89591 89592 89593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum174 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum174 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum174 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum175 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum175 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum175 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum176 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum176 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum176 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148605) =
      [(89591, 2), (89592, 2), (89593, 2)])

/-- Fully split scalar CSR row 148606, above 1155529. -/
theorem row_148606 : ordinaryPi (FullData.A.row (148606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155529) := ⟨Elkies28.K28Z042.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148606 : Fin 149155) 1155529
    Elkies28.K28Z042.datum177.translatedRoot Elkies28.K28Z042.datum178.translatedRoot Elkies28.K28Z042.datum179.translatedRoot
    Elkies28.K28Z042.datum177.exponent Elkies28.K28Z042.datum178.exponent Elkies28.K28Z042.datum179.exponent
    Elkies28.K28Z042.datum177.root Elkies28.K28Z042.datum178.root Elkies28.K28Z042.datum179.root
    89594 89595 89596
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum177 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum177 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum177 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum178 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum178 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum178 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum179 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum179 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum179 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89596, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148606) =
      [(89594, 2), (89595, 2), (89596, 2)])

/-- Fully split scalar CSR row 148607, above 1155569. -/
theorem row_148607 : ordinaryPi (FullData.A.row (148607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155569) := ⟨Elkies28.K28Z042.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148607 : Fin 149155) 1155569
    Elkies28.K28Z042.datum180.translatedRoot Elkies28.K28Z042.datum181.translatedRoot Elkies28.K28Z042.datum182.translatedRoot
    Elkies28.K28Z042.datum180.exponent Elkies28.K28Z042.datum181.exponent Elkies28.K28Z042.datum182.exponent
    Elkies28.K28Z042.datum180.root Elkies28.K28Z042.datum181.root Elkies28.K28Z042.datum182.root
    89597 89598 89599
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum180 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum180 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum180 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum181 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum181 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum181 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum182 ∈ Elkies28.K28C447.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum182 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum182 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89599, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148607) =
      [(89597, 2), (89598, 2), (89599, 2)])

/-- Fully split scalar CSR row 148608, above 1155607. -/
theorem row_148608 : ordinaryPi (FullData.A.row (148608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155607) := ⟨Elkies28.K28Z042.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148608 : Fin 149155) 1155607
    Elkies28.K28Z042.datum185.translatedRoot Elkies28.K28Z042.datum186.translatedRoot Elkies28.K28Z042.datum187.translatedRoot
    Elkies28.K28Z042.datum185.exponent Elkies28.K28Z042.datum186.exponent Elkies28.K28Z042.datum187.exponent
    Elkies28.K28Z042.datum185.root Elkies28.K28Z042.datum186.root Elkies28.K28Z042.datum187.root
    89602 89603 89604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum185 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum185 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum185 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum186 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum186 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum186 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum187 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum187 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum187 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148608) =
      [(89602, 2), (89603, 2), (89604, 2)])

/-- Fully split scalar CSR row 148609, above 1155659. -/
theorem row_148609 : ordinaryPi (FullData.A.row (148609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155659) := ⟨Elkies28.K28Z042.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148609 : Fin 149155) 1155659
    Elkies28.K28Z042.datum193.translatedRoot Elkies28.K28Z042.datum194.translatedRoot Elkies28.K28Z042.datum195.translatedRoot
    Elkies28.K28Z042.datum193.exponent Elkies28.K28Z042.datum194.exponent Elkies28.K28Z042.datum195.exponent
    Elkies28.K28Z042.datum193.root Elkies28.K28Z042.datum194.root Elkies28.K28Z042.datum195.root
    89610 89611 89612
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum193 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum193 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum193 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum194 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum194 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum194 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum195 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum195 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum195 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89612, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148609) =
      [(89610, 2), (89611, 2), (89612, 2)])

/-- Fully split scalar CSR row 148610, above 1155733. -/
theorem row_148610 : ordinaryPi (FullData.A.row (148610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155733) := ⟨Elkies28.K28Z042.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148610 : Fin 149155) 1155733
    Elkies28.K28Z042.datum198.translatedRoot Elkies28.K28Z042.datum199.translatedRoot Elkies28.K28Z042.datum200.translatedRoot
    Elkies28.K28Z042.datum198.exponent Elkies28.K28Z042.datum199.exponent Elkies28.K28Z042.datum200.exponent
    Elkies28.K28Z042.datum198.root Elkies28.K28Z042.datum199.root Elkies28.K28Z042.datum200.root
    89615 89616 89617
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum198 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum198 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum198 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum199 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum199 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum199 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum200 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum200 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum200 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89617, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148610) =
      [(89615, 2), (89616, 2), (89617, 2)])

/-- Fully split scalar CSR row 148611, above 1155919. -/
theorem row_148611 : ordinaryPi (FullData.A.row (148611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155919) := ⟨Elkies28.K28Z042.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148611 : Fin 149155) 1155919
    Elkies28.K28Z042.datum206.translatedRoot Elkies28.K28Z042.datum207.translatedRoot Elkies28.K28Z042.datum208.translatedRoot
    Elkies28.K28Z042.datum206.exponent Elkies28.K28Z042.datum207.exponent Elkies28.K28Z042.datum208.exponent
    Elkies28.K28Z042.datum206.root Elkies28.K28Z042.datum207.root Elkies28.K28Z042.datum208.root
    89623 89624 89625
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum206 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum206 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum206 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum207 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum207 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum207 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum208 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum208 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum208 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89625, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148611) =
      [(89623, 2), (89624, 2), (89625, 2)])

/-- Fully split scalar CSR row 148612, above 1155967. -/
theorem row_148612 : ordinaryPi (FullData.A.row (148612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1155967) := ⟨Elkies28.K28Z042.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148612 : Fin 149155) 1155967
    Elkies28.K28Z042.datum212.translatedRoot Elkies28.K28Z042.datum213.translatedRoot Elkies28.K28Z042.datum214.translatedRoot
    Elkies28.K28Z042.datum212.exponent Elkies28.K28Z042.datum213.exponent Elkies28.K28Z042.datum214.exponent
    Elkies28.K28Z042.datum212.root Elkies28.K28Z042.datum213.root Elkies28.K28Z042.datum214.root
    89629 89630 89631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum212 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum212 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum212 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum213 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum213 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum213 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum214 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum214 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum214 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148612) =
      [(89629, 2), (89630, 2), (89631, 2)])

/-- Fully split scalar CSR row 148613, above 1156087. -/
theorem row_148613 : ordinaryPi (FullData.A.row (148613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1156087) := ⟨Elkies28.K28Z042.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148613 : Fin 149155) 1156087
    Elkies28.K28Z042.datum223.translatedRoot Elkies28.K28Z042.datum224.translatedRoot Elkies28.K28Z042.datum225.translatedRoot
    Elkies28.K28Z042.datum223.exponent Elkies28.K28Z042.datum224.exponent Elkies28.K28Z042.datum225.exponent
    Elkies28.K28Z042.datum223.root Elkies28.K28Z042.datum224.root Elkies28.K28Z042.datum225.root
    89640 89641 89642
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum223 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum223 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum223 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum224 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum224 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum224 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum225 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum225 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum225 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89642, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148613) =
      [(89640, 2), (89641, 2), (89642, 2)])

/-- Fully split scalar CSR row 148614, above 1156261. -/
theorem row_148614 : ordinaryPi (FullData.A.row (148614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1156261) := ⟨Elkies28.K28Z042.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148614 : Fin 149155) 1156261
    Elkies28.K28Z042.datum232.translatedRoot Elkies28.K28Z042.datum233.translatedRoot Elkies28.K28Z042.datum234.translatedRoot
    Elkies28.K28Z042.datum232.exponent Elkies28.K28Z042.datum233.exponent Elkies28.K28Z042.datum234.exponent
    Elkies28.K28Z042.datum232.root Elkies28.K28Z042.datum233.root Elkies28.K28Z042.datum234.root
    89649 89650 89651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum232 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum232 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum232 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum233 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum233 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum233 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum234 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum234 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum234 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148614) =
      [(89649, 2), (89650, 2), (89651, 2)])

/-- Fully split scalar CSR row 148615, above 1156297. -/
theorem row_148615 : ordinaryPi (FullData.A.row (148615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1156297) := ⟨Elkies28.K28Z042.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148615 : Fin 149155) 1156297
    Elkies28.K28Z042.datum237.translatedRoot Elkies28.K28Z042.datum238.translatedRoot Elkies28.K28Z042.datum239.translatedRoot
    Elkies28.K28Z042.datum237.exponent Elkies28.K28Z042.datum238.exponent Elkies28.K28Z042.datum239.exponent
    Elkies28.K28Z042.datum237.root Elkies28.K28Z042.datum238.root Elkies28.K28Z042.datum239.root
    89654 89655 89656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum237 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum237 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum237 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum238 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum238 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum238 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum239 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum239 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum239 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148615) =
      [(89654, 2), (89655, 2), (89656, 2)])

/-- Fully split scalar CSR row 148616, above 1156483. -/
theorem row_148616 : ordinaryPi (FullData.A.row (148616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1156483) := ⟨Elkies28.K28Z042.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148616 : Fin 149155) 1156483
    Elkies28.K28Z042.datum249.translatedRoot Elkies28.K28Z042.datum250.translatedRoot Elkies28.K28Z042.datum251.translatedRoot
    Elkies28.K28Z042.datum249.exponent Elkies28.K28Z042.datum250.exponent Elkies28.K28Z042.datum251.exponent
    Elkies28.K28Z042.datum249.root Elkies28.K28Z042.datum250.root Elkies28.K28Z042.datum251.root
    89666 89667 89668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum249 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum249 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum249 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum250 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum250 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum250 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum251 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum251 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum251 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148616) =
      [(89666, 2), (89667, 2), (89668, 2)])

/-- Fully split scalar CSR row 148617, above 1156553. -/
theorem row_148617 : ordinaryPi (FullData.A.row (148617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1156553) := ⟨Elkies28.K28Z042.datum255.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148617 : Fin 149155) 1156553
    Elkies28.K28Z042.datum255.translatedRoot Elkies28.K28Z042.datum256.translatedRoot Elkies28.K28Z042.datum257.translatedRoot
    Elkies28.K28Z042.datum255.exponent Elkies28.K28Z042.datum256.exponent Elkies28.K28Z042.datum257.exponent
    Elkies28.K28Z042.datum255.root Elkies28.K28Z042.datum256.root Elkies28.K28Z042.datum257.root
    89672 89673 89674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum255 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum255 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum255 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum256 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum256 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum256 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum257 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum257 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum257 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148617) =
      [(89672, 2), (89673, 2), (89674, 2)])

/-- Fully split scalar CSR row 148618, above 1156633. -/
theorem row_148618 : ordinaryPi (FullData.A.row (148618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1156633) := ⟨Elkies28.K28Z042.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148618 : Fin 149155) 1156633
    Elkies28.K28Z042.datum262.translatedRoot Elkies28.K28Z042.datum263.translatedRoot Elkies28.K28Z042.datum264.translatedRoot
    Elkies28.K28Z042.datum262.exponent Elkies28.K28Z042.datum263.exponent Elkies28.K28Z042.datum264.exponent
    Elkies28.K28Z042.datum262.root Elkies28.K28Z042.datum263.root Elkies28.K28Z042.datum264.root
    89679 89680 89681
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum262 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum262 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum262 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum263 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum263 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum263 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum264 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum264 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum264 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89681, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148618) =
      [(89679, 2), (89680, 2), (89681, 2)])

/-- Fully split scalar CSR row 148619, above 1156711. -/
theorem row_148619 : ordinaryPi (FullData.A.row (148619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1156711) := ⟨Elkies28.K28Z042.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148619 : Fin 149155) 1156711
    Elkies28.K28Z042.datum266.translatedRoot Elkies28.K28Z042.datum267.translatedRoot Elkies28.K28Z042.datum268.translatedRoot
    Elkies28.K28Z042.datum266.exponent Elkies28.K28Z042.datum267.exponent Elkies28.K28Z042.datum268.exponent
    Elkies28.K28Z042.datum266.root Elkies28.K28Z042.datum267.root Elkies28.K28Z042.datum268.root
    89683 89684 89685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum266 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum266 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum266 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum267 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum267 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum267 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum268 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum268 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum268 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148619) =
      [(89683, 2), (89684, 2), (89685, 2)])

/-- Fully split scalar CSR row 148620, above 1156751. -/
theorem row_148620 : ordinaryPi (FullData.A.row (148620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1156751) := ⟨Elkies28.K28Z042.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148620 : Fin 149155) 1156751
    Elkies28.K28Z042.datum271.translatedRoot Elkies28.K28Z042.datum272.translatedRoot Elkies28.K28Z042.datum273.translatedRoot
    Elkies28.K28Z042.datum271.exponent Elkies28.K28Z042.datum272.exponent Elkies28.K28Z042.datum273.exponent
    Elkies28.K28Z042.datum271.root Elkies28.K28Z042.datum272.root Elkies28.K28Z042.datum273.root
    89688 89689 89690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum271 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum271 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum271 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum272 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum272 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum272 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum273 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum273 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum273 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148620) =
      [(89688, 2), (89689, 2), (89690, 2)])

/-- Fully split scalar CSR row 148621, above 1156769. -/
theorem row_148621 : ordinaryPi (FullData.A.row (148621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1156769) := ⟨Elkies28.K28Z042.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148621 : Fin 149155) 1156769
    Elkies28.K28Z042.datum274.translatedRoot Elkies28.K28Z042.datum275.translatedRoot Elkies28.K28Z042.datum276.translatedRoot
    Elkies28.K28Z042.datum274.exponent Elkies28.K28Z042.datum275.exponent Elkies28.K28Z042.datum276.exponent
    Elkies28.K28Z042.datum274.root Elkies28.K28Z042.datum275.root Elkies28.K28Z042.datum276.root
    89691 89692 89693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum274 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum274 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum274 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum275 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum275 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum275 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum276 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum276 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum276 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148621) =
      [(89691, 2), (89692, 2), (89693, 2)])

/-- Fully split scalar CSR row 148622, above 1157099. -/
theorem row_148622 : ordinaryPi (FullData.A.row (148622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1157099) := ⟨Elkies28.K28Z042.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148622 : Fin 149155) 1157099
    Elkies28.K28Z042.datum292.translatedRoot Elkies28.K28Z042.datum293.translatedRoot Elkies28.K28Z042.datum294.translatedRoot
    Elkies28.K28Z042.datum292.exponent Elkies28.K28Z042.datum293.exponent Elkies28.K28Z042.datum294.exponent
    Elkies28.K28Z042.datum292.root Elkies28.K28Z042.datum293.root Elkies28.K28Z042.datum294.root
    89709 89710 89711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum292 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum292 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum292 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum293 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum293 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum293 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum294 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum294 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum294 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148622) =
      [(89709, 2), (89710, 2), (89711, 2)])

/-- Fully split scalar CSR row 148623, above 1157293. -/
theorem row_148623 : ordinaryPi (FullData.A.row (148623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1157293) := ⟨Elkies28.K28Z042.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148623 : Fin 149155) 1157293
    Elkies28.K28Z042.datum304.translatedRoot Elkies28.K28Z042.datum305.translatedRoot Elkies28.K28Z042.datum306.translatedRoot
    Elkies28.K28Z042.datum304.exponent Elkies28.K28Z042.datum305.exponent Elkies28.K28Z042.datum306.exponent
    Elkies28.K28Z042.datum304.root Elkies28.K28Z042.datum305.root Elkies28.K28Z042.datum306.root
    89721 89722 89723
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum304 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum304 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum304 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum305 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum305 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum305 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum306 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum306 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum306 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89723, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148623) =
      [(89721, 2), (89722, 2), (89723, 2)])

/-- Fully split scalar CSR row 148624, above 1157333. -/
theorem row_148624 : ordinaryPi (FullData.A.row (148624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1157333) := ⟨Elkies28.K28Z042.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148624 : Fin 149155) 1157333
    Elkies28.K28Z042.datum308.translatedRoot Elkies28.K28Z042.datum309.translatedRoot Elkies28.K28Z042.datum310.translatedRoot
    Elkies28.K28Z042.datum308.exponent Elkies28.K28Z042.datum309.exponent Elkies28.K28Z042.datum310.exponent
    Elkies28.K28Z042.datum308.root Elkies28.K28Z042.datum309.root Elkies28.K28Z042.datum310.root
    89725 89726 89727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum308 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum308 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum308 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum309 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum309 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum309 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum310 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum310 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum310 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148624) =
      [(89725, 2), (89726, 2), (89727, 2)])

/-- Fully split scalar CSR row 148625, above 1157339. -/
theorem row_148625 : ordinaryPi (FullData.A.row (148625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1157339) := ⟨Elkies28.K28Z042.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148625 : Fin 149155) 1157339
    Elkies28.K28Z042.datum311.translatedRoot Elkies28.K28Z042.datum312.translatedRoot Elkies28.K28Z042.datum313.translatedRoot
    Elkies28.K28Z042.datum311.exponent Elkies28.K28Z042.datum312.exponent Elkies28.K28Z042.datum313.exponent
    Elkies28.K28Z042.datum311.root Elkies28.K28Z042.datum312.root Elkies28.K28Z042.datum313.root
    89728 89729 89730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum311 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum311 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum311 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum312 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum312 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum312 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum313 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum313 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum313 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148625) =
      [(89728, 2), (89729, 2), (89730, 2)])

/-- Fully split scalar CSR row 148626, above 1157363. -/
theorem row_148626 : ordinaryPi (FullData.A.row (148626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1157363) := ⟨Elkies28.K28Z042.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148626 : Fin 149155) 1157363
    Elkies28.K28Z042.datum315.translatedRoot Elkies28.K28Z042.datum316.translatedRoot Elkies28.K28Z042.datum317.translatedRoot
    Elkies28.K28Z042.datum315.exponent Elkies28.K28Z042.datum316.exponent Elkies28.K28Z042.datum317.exponent
    Elkies28.K28Z042.datum315.root Elkies28.K28Z042.datum316.root Elkies28.K28Z042.datum317.root
    89732 89733 89734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum315 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum315 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum315 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum316 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum316 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum316 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum317 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum317 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum317 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148626) =
      [(89732, 2), (89733, 2), (89734, 2)])

/-- Fully split scalar CSR row 148627, above 1157449. -/
theorem row_148627 : ordinaryPi (FullData.A.row (148627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1157449) := ⟨Elkies28.K28Z042.datum319.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148627 : Fin 149155) 1157449
    Elkies28.K28Z042.datum319.translatedRoot Elkies28.K28Z042.datum320.translatedRoot Elkies28.K28Z042.datum321.translatedRoot
    Elkies28.K28Z042.datum319.exponent Elkies28.K28Z042.datum320.exponent Elkies28.K28Z042.datum321.exponent
    Elkies28.K28Z042.datum319.root Elkies28.K28Z042.datum320.root Elkies28.K28Z042.datum321.root
    89736 89737 89738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum319 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum319 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum319 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum320 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum320 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum320 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum321 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum321 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum321 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148627) =
      [(89736, 2), (89737, 2), (89738, 2)])

/-- Fully split scalar CSR row 148628, above 1157773. -/
theorem row_148628 : ordinaryPi (FullData.A.row (148628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1157773) := ⟨Elkies28.K28Z042.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148628 : Fin 149155) 1157773
    Elkies28.K28Z042.datum333.translatedRoot Elkies28.K28Z042.datum334.translatedRoot Elkies28.K28Z042.datum335.translatedRoot
    Elkies28.K28Z042.datum333.exponent Elkies28.K28Z042.datum334.exponent Elkies28.K28Z042.datum335.exponent
    Elkies28.K28Z042.datum333.root Elkies28.K28Z042.datum334.root Elkies28.K28Z042.datum335.root
    89750 89751 89752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum333 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum333 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum333 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum334 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum334 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum334 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum335 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum335 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum335 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148628) =
      [(89750, 2), (89751, 2), (89752, 2)])

/-- Fully split scalar CSR row 148629, above 1157851. -/
theorem row_148629 : ordinaryPi (FullData.A.row (148629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1157851) := ⟨Elkies28.K28Z042.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148629 : Fin 149155) 1157851
    Elkies28.K28Z042.datum340.translatedRoot Elkies28.K28Z042.datum341.translatedRoot Elkies28.K28Z042.datum342.translatedRoot
    Elkies28.K28Z042.datum340.exponent Elkies28.K28Z042.datum341.exponent Elkies28.K28Z042.datum342.exponent
    Elkies28.K28Z042.datum340.root Elkies28.K28Z042.datum341.root Elkies28.K28Z042.datum342.root
    89757 89758 89759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum340 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum340 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum340 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum341 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum341 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum341 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum342 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum342 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum342 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148629) =
      [(89757, 2), (89758, 2), (89759, 2)])

/-- Fully split scalar CSR row 148630, above 1157869. -/
theorem row_148630 : ordinaryPi (FullData.A.row (148630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1157869) := ⟨Elkies28.K28Z042.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148630 : Fin 149155) 1157869
    Elkies28.K28Z042.datum343.translatedRoot Elkies28.K28Z042.datum344.translatedRoot Elkies28.K28Z042.datum345.translatedRoot
    Elkies28.K28Z042.datum343.exponent Elkies28.K28Z042.datum344.exponent Elkies28.K28Z042.datum345.exponent
    Elkies28.K28Z042.datum343.root Elkies28.K28Z042.datum344.root Elkies28.K28Z042.datum345.root
    89760 89761 89762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum343 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum343 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum343 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum344 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum344 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum344 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum345 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum345 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum345 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148630) =
      [(89760, 2), (89761, 2), (89762, 2)])

/-- Fully split scalar CSR row 148631, above 1157873. -/
theorem row_148631 : ordinaryPi (FullData.A.row (148631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1157873) := ⟨Elkies28.K28Z042.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148631 : Fin 149155) 1157873
    Elkies28.K28Z042.datum346.translatedRoot Elkies28.K28Z042.datum347.translatedRoot Elkies28.K28Z042.datum348.translatedRoot
    Elkies28.K28Z042.datum346.exponent Elkies28.K28Z042.datum347.exponent Elkies28.K28Z042.datum348.exponent
    Elkies28.K28Z042.datum346.root Elkies28.K28Z042.datum347.root Elkies28.K28Z042.datum348.root
    89763 89764 89765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum346 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum346 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum346 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum347 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum347 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum347 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum348 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum348 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum348 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148631) =
      [(89763, 2), (89764, 2), (89765, 2)])

/-- Fully split scalar CSR row 148632, above 1158121. -/
theorem row_148632 : ordinaryPi (FullData.A.row (148632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158121) := ⟨Elkies28.K28Z042.datum357.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148632 : Fin 149155) 1158121
    Elkies28.K28Z042.datum357.translatedRoot Elkies28.K28Z042.datum358.translatedRoot Elkies28.K28Z042.datum359.translatedRoot
    Elkies28.K28Z042.datum357.exponent Elkies28.K28Z042.datum358.exponent Elkies28.K28Z042.datum359.exponent
    Elkies28.K28Z042.datum357.root Elkies28.K28Z042.datum358.root Elkies28.K28Z042.datum359.root
    89774 89775 89776
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum357 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum357 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum357 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum358 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum358 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum358 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum359 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum359 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum359 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89776, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148632) =
      [(89774, 2), (89775, 2), (89776, 2)])

/-- Fully split scalar CSR row 148633, above 1158139. -/
theorem row_148633 : ordinaryPi (FullData.A.row (148633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158139) := ⟨Elkies28.K28Z042.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148633 : Fin 149155) 1158139
    Elkies28.K28Z042.datum361.translatedRoot Elkies28.K28Z042.datum362.translatedRoot Elkies28.K28Z042.datum363.translatedRoot
    Elkies28.K28Z042.datum361.exponent Elkies28.K28Z042.datum362.exponent Elkies28.K28Z042.datum363.exponent
    Elkies28.K28Z042.datum361.root Elkies28.K28Z042.datum362.root Elkies28.K28Z042.datum363.root
    89778 89779 89780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum361 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum361 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum361 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum362 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum362 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum362 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum363 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum363 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum363 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148633) =
      [(89778, 2), (89779, 2), (89780, 2)])

/-- Fully split scalar CSR row 148634, above 1158217. -/
theorem row_148634 : ordinaryPi (FullData.A.row (148634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158217) := ⟨Elkies28.K28Z042.datum367.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148634 : Fin 149155) 1158217
    Elkies28.K28Z042.datum367.translatedRoot Elkies28.K28Z042.datum368.translatedRoot Elkies28.K28Z042.datum369.translatedRoot
    Elkies28.K28Z042.datum367.exponent Elkies28.K28Z042.datum368.exponent Elkies28.K28Z042.datum369.exponent
    Elkies28.K28Z042.datum367.root Elkies28.K28Z042.datum368.root Elkies28.K28Z042.datum369.root
    89784 89785 89786
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum367 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum367 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum367 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum368 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum368 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum368 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum369 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum369 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum369 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89786, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148634) =
      [(89784, 2), (89785, 2), (89786, 2)])

/-- Fully split scalar CSR row 148635, above 1158341. -/
theorem row_148635 : ordinaryPi (FullData.A.row (148635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158341) := ⟨Elkies28.K28Z042.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148635 : Fin 149155) 1158341
    Elkies28.K28Z042.datum376.translatedRoot Elkies28.K28Z042.datum377.translatedRoot Elkies28.K28Z042.datum378.translatedRoot
    Elkies28.K28Z042.datum376.exponent Elkies28.K28Z042.datum377.exponent Elkies28.K28Z042.datum378.exponent
    Elkies28.K28Z042.datum376.root Elkies28.K28Z042.datum377.root Elkies28.K28Z042.datum378.root
    89793 89794 89795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum376 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum376 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum376 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum377 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum377 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum377 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum378 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum378 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum378 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148635) =
      [(89793, 2), (89794, 2), (89795, 2)])

/-- Fully split scalar CSR row 148636, above 1158361. -/
theorem row_148636 : ordinaryPi (FullData.A.row (148636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158361) := ⟨Elkies28.K28Z042.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148636 : Fin 149155) 1158361
    Elkies28.K28Z042.datum379.translatedRoot Elkies28.K28Z042.datum380.translatedRoot Elkies28.K28Z042.datum381.translatedRoot
    Elkies28.K28Z042.datum379.exponent Elkies28.K28Z042.datum380.exponent Elkies28.K28Z042.datum381.exponent
    Elkies28.K28Z042.datum379.root Elkies28.K28Z042.datum380.root Elkies28.K28Z042.datum381.root
    89796 89797 89798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum379 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum379 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum379 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum380 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum380 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum380 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum381 ∈ Elkies28.K28C448.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum381 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum381 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148636) =
      [(89796, 2), (89797, 2), (89798, 2)])

/-- Fully split scalar CSR row 148637, above 1158401. -/
theorem row_148637 : ordinaryPi (FullData.A.row (148637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158401) := ⟨Elkies28.K28Z042.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148637 : Fin 149155) 1158401
    Elkies28.K28Z042.datum383.translatedRoot Elkies28.K28Z042.datum384.translatedRoot Elkies28.K28Z042.datum385.translatedRoot
    Elkies28.K28Z042.datum383.exponent Elkies28.K28Z042.datum384.exponent Elkies28.K28Z042.datum385.exponent
    Elkies28.K28Z042.datum383.root Elkies28.K28Z042.datum384.root Elkies28.K28Z042.datum385.root
    89800 89801 89802
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum383 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum383 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum383 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum384 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum384 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum384 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum385 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum385 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum385 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89802, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148637) =
      [(89800, 2), (89801, 2), (89802, 2)])

/-- Fully split scalar CSR row 148638, above 1158481. -/
theorem row_148638 : ordinaryPi (FullData.A.row (148638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158481) := ⟨Elkies28.K28Z042.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148638 : Fin 149155) 1158481
    Elkies28.K28Z042.datum391.translatedRoot Elkies28.K28Z042.datum392.translatedRoot Elkies28.K28Z042.datum393.translatedRoot
    Elkies28.K28Z042.datum391.exponent Elkies28.K28Z042.datum392.exponent Elkies28.K28Z042.datum393.exponent
    Elkies28.K28Z042.datum391.root Elkies28.K28Z042.datum392.root Elkies28.K28Z042.datum393.root
    89808 89809 89810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum391 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum391 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum391 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum392 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum392 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum392 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum393 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum393 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum393 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148638) =
      [(89808, 2), (89809, 2), (89810, 2)])

/-- Fully split scalar CSR row 148639, above 1158569. -/
theorem row_148639 : ordinaryPi (FullData.A.row (148639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158569) := ⟨Elkies28.K28Z042.datum400.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148639 : Fin 149155) 1158569
    Elkies28.K28Z042.datum400.translatedRoot Elkies28.K28Z042.datum401.translatedRoot Elkies28.K28Z042.datum402.translatedRoot
    Elkies28.K28Z042.datum400.exponent Elkies28.K28Z042.datum401.exponent Elkies28.K28Z042.datum402.exponent
    Elkies28.K28Z042.datum400.root Elkies28.K28Z042.datum401.root Elkies28.K28Z042.datum402.root
    89817 89818 89819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum400 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum400 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum400 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum401 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum401 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum401 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum402 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum402 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum402 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148639) =
      [(89817, 2), (89818, 2), (89819, 2)])

/-- Fully split scalar CSR row 148640, above 1158617. -/
theorem row_148640 : ordinaryPi (FullData.A.row (148640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158617) := ⟨Elkies28.K28Z042.datum405.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148640 : Fin 149155) 1158617
    Elkies28.K28Z042.datum405.translatedRoot Elkies28.K28Z042.datum406.translatedRoot Elkies28.K28Z042.datum407.translatedRoot
    Elkies28.K28Z042.datum405.exponent Elkies28.K28Z042.datum406.exponent Elkies28.K28Z042.datum407.exponent
    Elkies28.K28Z042.datum405.root Elkies28.K28Z042.datum406.root Elkies28.K28Z042.datum407.root
    89822 89823 89824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum405 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum405 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum405 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum406 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum406 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum406 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum407 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum407 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum407 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148640) =
      [(89822, 2), (89823, 2), (89824, 2)])

/-- Fully split scalar CSR row 148641, above 1158713. -/
theorem row_148641 : ordinaryPi (FullData.A.row (148641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158713) := ⟨Elkies28.K28Z042.datum411.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148641 : Fin 149155) 1158713
    Elkies28.K28Z042.datum411.translatedRoot Elkies28.K28Z042.datum412.translatedRoot Elkies28.K28Z042.datum413.translatedRoot
    Elkies28.K28Z042.datum411.exponent Elkies28.K28Z042.datum412.exponent Elkies28.K28Z042.datum413.exponent
    Elkies28.K28Z042.datum411.root Elkies28.K28Z042.datum412.root Elkies28.K28Z042.datum413.root
    89828 89829 89830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum411 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum411 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum411 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum412 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum412 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum412 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum413 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum413 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum413 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148641) =
      [(89828, 2), (89829, 2), (89830, 2)])

/-- Fully split scalar CSR row 148642, above 1158761. -/
theorem row_148642 : ordinaryPi (FullData.A.row (148642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158761) := ⟨Elkies28.K28Z042.datum416.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148642 : Fin 149155) 1158761
    Elkies28.K28Z042.datum416.translatedRoot Elkies28.K28Z042.datum417.translatedRoot Elkies28.K28Z042.datum418.translatedRoot
    Elkies28.K28Z042.datum416.exponent Elkies28.K28Z042.datum417.exponent Elkies28.K28Z042.datum418.exponent
    Elkies28.K28Z042.datum416.root Elkies28.K28Z042.datum417.root Elkies28.K28Z042.datum418.root
    89833 89834 89835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum416 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum416 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum416 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum417 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum417 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum417 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum418 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum418 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum418 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148642) =
      [(89833, 2), (89834, 2), (89835, 2)])

/-- Fully split scalar CSR row 148643, above 1158827. -/
theorem row_148643 : ordinaryPi (FullData.A.row (148643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158827) := ⟨Elkies28.K28Z042.datum422.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148643 : Fin 149155) 1158827
    Elkies28.K28Z042.datum422.translatedRoot Elkies28.K28Z042.datum423.translatedRoot Elkies28.K28Z042.datum424.translatedRoot
    Elkies28.K28Z042.datum422.exponent Elkies28.K28Z042.datum423.exponent Elkies28.K28Z042.datum424.exponent
    Elkies28.K28Z042.datum422.root Elkies28.K28Z042.datum423.root Elkies28.K28Z042.datum424.root
    89839 89840 89841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum422 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum422 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum422 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum423 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum423 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum423 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum424 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum424 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum424 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148643) =
      [(89839, 2), (89840, 2), (89841, 2)])

/-- Fully split scalar CSR row 148644, above 1158847. -/
theorem row_148644 : ordinaryPi (FullData.A.row (148644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158847) := ⟨Elkies28.K28Z042.datum426.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148644 : Fin 149155) 1158847
    Elkies28.K28Z042.datum426.translatedRoot Elkies28.K28Z042.datum427.translatedRoot Elkies28.K28Z042.datum428.translatedRoot
    Elkies28.K28Z042.datum426.exponent Elkies28.K28Z042.datum427.exponent Elkies28.K28Z042.datum428.exponent
    Elkies28.K28Z042.datum426.root Elkies28.K28Z042.datum427.root Elkies28.K28Z042.datum428.root
    89843 89844 89845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum426 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum426 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum426 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum427 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum427 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum427 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum428 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum428 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum428 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148644) =
      [(89843, 2), (89844, 2), (89845, 2)])

/-- Fully split scalar CSR row 148645, above 1158881. -/
theorem row_148645 : ordinaryPi (FullData.A.row (148645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158881) := ⟨Elkies28.K28Z042.datum430.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148645 : Fin 149155) 1158881
    Elkies28.K28Z042.datum430.translatedRoot Elkies28.K28Z042.datum431.translatedRoot Elkies28.K28Z042.datum432.translatedRoot
    Elkies28.K28Z042.datum430.exponent Elkies28.K28Z042.datum431.exponent Elkies28.K28Z042.datum432.exponent
    Elkies28.K28Z042.datum430.root Elkies28.K28Z042.datum431.root Elkies28.K28Z042.datum432.root
    89847 89848 89849
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum430 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum430 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum430 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum431 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum431 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum431 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum432 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum432 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum432 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89849, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148645) =
      [(89847, 2), (89848, 2), (89849, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
