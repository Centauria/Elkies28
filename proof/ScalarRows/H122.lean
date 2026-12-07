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
/-- Fully split scalar CSR row 145846, above 925679. -/
theorem row_145846 : ordinaryPi (FullData.A.row (145846 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 925679) := ⟨Elkies28.K28Z025.datum652.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145846 : Fin 149155) 925679
    Elkies28.K28Z025.datum652.translatedRoot Elkies28.K28Z025.datum653.translatedRoot Elkies28.K28Z025.datum654.translatedRoot
    Elkies28.K28Z025.datum652.exponent Elkies28.K28Z025.datum653.exponent Elkies28.K28Z025.datum654.exponent
    Elkies28.K28Z025.datum652.root Elkies28.K28Z025.datum653.root Elkies28.K28Z025.datum654.root
    73069 73070 73071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum652 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum652 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum652 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum653 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum653 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum653 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum654 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum654 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum654 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145846) =
      [(73069, 2), (73070, 2), (73071, 2)])

/-- Fully split scalar CSR row 145847, above 925721. -/
theorem row_145847 : ordinaryPi (FullData.A.row (145847 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 925721) := ⟨Elkies28.K28Z025.datum655.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145847 : Fin 149155) 925721
    Elkies28.K28Z025.datum655.translatedRoot Elkies28.K28Z025.datum656.translatedRoot Elkies28.K28Z025.datum657.translatedRoot
    Elkies28.K28Z025.datum655.exponent Elkies28.K28Z025.datum656.exponent Elkies28.K28Z025.datum657.exponent
    Elkies28.K28Z025.datum655.root Elkies28.K28Z025.datum656.root Elkies28.K28Z025.datum657.root
    73072 73073 73074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum655 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum655 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum655 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum656 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum656 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum656 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum657 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum657 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum657 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145847) =
      [(73072, 2), (73073, 2), (73074, 2)])

/-- Fully split scalar CSR row 145848, above 925831. -/
theorem row_145848 : ordinaryPi (FullData.A.row (145848 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 925831) := ⟨Elkies28.K28Z025.datum662.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145848 : Fin 149155) 925831
    Elkies28.K28Z025.datum662.translatedRoot Elkies28.K28Z025.datum663.translatedRoot Elkies28.K28Z025.datum664.translatedRoot
    Elkies28.K28Z025.datum662.exponent Elkies28.K28Z025.datum663.exponent Elkies28.K28Z025.datum664.exponent
    Elkies28.K28Z025.datum662.root Elkies28.K28Z025.datum663.root Elkies28.K28Z025.datum664.root
    73079 73080 73081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum662 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum662 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum662 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum663 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum663 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum663 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum664 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum664 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum664 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145848) =
      [(73079, 2), (73080, 2), (73081, 2)])

/-- Fully split scalar CSR row 145849, above 926099. -/
theorem row_145849 : ordinaryPi (FullData.A.row (145849 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 926099) := ⟨Elkies28.K28Z025.datum678.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145849 : Fin 149155) 926099
    Elkies28.K28Z025.datum678.translatedRoot Elkies28.K28Z025.datum679.translatedRoot Elkies28.K28Z025.datum680.translatedRoot
    Elkies28.K28Z025.datum678.exponent Elkies28.K28Z025.datum679.exponent Elkies28.K28Z025.datum680.exponent
    Elkies28.K28Z025.datum678.root Elkies28.K28Z025.datum679.root Elkies28.K28Z025.datum680.root
    73095 73096 73097
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum678 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum678 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum678 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum679 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum679 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum679 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum680 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum680 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum680 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73097, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145849) =
      [(73095, 2), (73096, 2), (73097, 2)])

/-- Fully split scalar CSR row 145850, above 926183. -/
theorem row_145850 : ordinaryPi (FullData.A.row (145850 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 926183) := ⟨Elkies28.K28Z025.datum685.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145850 : Fin 149155) 926183
    Elkies28.K28Z025.datum685.translatedRoot Elkies28.K28Z025.datum686.translatedRoot Elkies28.K28Z025.datum687.translatedRoot
    Elkies28.K28Z025.datum685.exponent Elkies28.K28Z025.datum686.exponent Elkies28.K28Z025.datum687.exponent
    Elkies28.K28Z025.datum685.root Elkies28.K28Z025.datum686.root Elkies28.K28Z025.datum687.root
    73102 73103 73104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum685 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum685 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum685 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum686 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum686 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum686 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum687 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum687 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum687 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145850) =
      [(73102, 2), (73103, 2), (73104, 2)])

/-- Fully split scalar CSR row 145851, above 926239. -/
theorem row_145851 : ordinaryPi (FullData.A.row (145851 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 926239) := ⟨Elkies28.K28Z025.datum689.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145851 : Fin 149155) 926239
    Elkies28.K28Z025.datum689.translatedRoot Elkies28.K28Z025.datum690.translatedRoot Elkies28.K28Z025.datum691.translatedRoot
    Elkies28.K28Z025.datum689.exponent Elkies28.K28Z025.datum690.exponent Elkies28.K28Z025.datum691.exponent
    Elkies28.K28Z025.datum689.root Elkies28.K28Z025.datum690.root Elkies28.K28Z025.datum691.root
    73106 73107 73108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum689 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum689 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum689 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum690 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum690 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum690 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum691 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum691 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum691 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145851) =
      [(73106, 2), (73107, 2), (73108, 2)])

/-- Fully split scalar CSR row 145852, above 926353. -/
theorem row_145852 : ordinaryPi (FullData.A.row (145852 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 926353) := ⟨Elkies28.K28Z025.datum695.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145852 : Fin 149155) 926353
    Elkies28.K28Z025.datum695.translatedRoot Elkies28.K28Z025.datum696.translatedRoot Elkies28.K28Z025.datum697.translatedRoot
    Elkies28.K28Z025.datum695.exponent Elkies28.K28Z025.datum696.exponent Elkies28.K28Z025.datum697.exponent
    Elkies28.K28Z025.datum695.root Elkies28.K28Z025.datum696.root Elkies28.K28Z025.datum697.root
    73112 73113 73114
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum695 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum695 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum695 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum696 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum696 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum696 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum697 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum697 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum697 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73114, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145852) =
      [(73112, 2), (73113, 2), (73114, 2)])

/-- Fully split scalar CSR row 145853, above 926399. -/
theorem row_145853 : ordinaryPi (FullData.A.row (145853 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 926399) := ⟨Elkies28.K28Z025.datum699.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145853 : Fin 149155) 926399
    Elkies28.K28Z025.datum699.translatedRoot Elkies28.K28Z025.datum700.translatedRoot Elkies28.K28Z025.datum701.translatedRoot
    Elkies28.K28Z025.datum699.exponent Elkies28.K28Z025.datum700.exponent Elkies28.K28Z025.datum701.exponent
    Elkies28.K28Z025.datum699.root Elkies28.K28Z025.datum700.root Elkies28.K28Z025.datum701.root
    73116 73117 73118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum699 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum699 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum699 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum700 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum700 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum700 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum701 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum701 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum701 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145853) =
      [(73116, 2), (73117, 2), (73118, 2)])

/-- Fully split scalar CSR row 145854, above 926461. -/
theorem row_145854 : ordinaryPi (FullData.A.row (145854 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 926461) := ⟨Elkies28.K28Z025.datum705.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145854 : Fin 149155) 926461
    Elkies28.K28Z025.datum705.translatedRoot Elkies28.K28Z025.datum706.translatedRoot Elkies28.K28Z025.datum707.translatedRoot
    Elkies28.K28Z025.datum705.exponent Elkies28.K28Z025.datum706.exponent Elkies28.K28Z025.datum707.exponent
    Elkies28.K28Z025.datum705.root Elkies28.K28Z025.datum706.root Elkies28.K28Z025.datum707.root
    73122 73123 73124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum705 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum705 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum705 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum706 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum706 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum706 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum707 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum707 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum707 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145854) =
      [(73122, 2), (73123, 2), (73124, 2)])

/-- Fully split scalar CSR row 145855, above 926537. -/
theorem row_145855 : ordinaryPi (FullData.A.row (145855 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 926537) := ⟨Elkies28.K28Z025.datum710.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145855 : Fin 149155) 926537
    Elkies28.K28Z025.datum710.translatedRoot Elkies28.K28Z025.datum711.translatedRoot Elkies28.K28Z025.datum712.translatedRoot
    Elkies28.K28Z025.datum710.exponent Elkies28.K28Z025.datum711.exponent Elkies28.K28Z025.datum712.exponent
    Elkies28.K28Z025.datum710.root Elkies28.K28Z025.datum711.root Elkies28.K28Z025.datum712.root
    73127 73128 73129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum710 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum710 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum710 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum711 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum711 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum711 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum712 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum712 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum712 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145855) =
      [(73127, 2), (73128, 2), (73129, 2)])

/-- Fully split scalar CSR row 145856, above 926657. -/
theorem row_145856 : ordinaryPi (FullData.A.row (145856 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 926657) := ⟨Elkies28.K28Z025.datum717.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145856 : Fin 149155) 926657
    Elkies28.K28Z025.datum717.translatedRoot Elkies28.K28Z025.datum718.translatedRoot Elkies28.K28Z025.datum719.translatedRoot
    Elkies28.K28Z025.datum717.exponent Elkies28.K28Z025.datum718.exponent Elkies28.K28Z025.datum719.exponent
    Elkies28.K28Z025.datum717.root Elkies28.K28Z025.datum718.root Elkies28.K28Z025.datum719.root
    73134 73135 73136
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum717 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum717 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum717 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum718 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum718 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum718 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum719 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum719 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum719 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73136, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145856) =
      [(73134, 2), (73135, 2), (73136, 2)])

/-- Fully split scalar CSR row 145857, above 926669. -/
theorem row_145857 : ordinaryPi (FullData.A.row (145857 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 926669) := ⟨Elkies28.K28Z025.datum721.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145857 : Fin 149155) 926669
    Elkies28.K28Z025.datum721.translatedRoot Elkies28.K28Z025.datum722.translatedRoot Elkies28.K28Z025.datum723.translatedRoot
    Elkies28.K28Z025.datum721.exponent Elkies28.K28Z025.datum722.exponent Elkies28.K28Z025.datum723.exponent
    Elkies28.K28Z025.datum721.root Elkies28.K28Z025.datum722.root Elkies28.K28Z025.datum723.root
    73138 73139 73140
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum721 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum721 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum721 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum722 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum722 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum722 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum723 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum723 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum723 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73140, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145857) =
      [(73138, 2), (73139, 2), (73140, 2)])

/-- Fully split scalar CSR row 145858, above 926741. -/
theorem row_145858 : ordinaryPi (FullData.A.row (145858 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 926741) := ⟨Elkies28.K28Z025.datum727.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145858 : Fin 149155) 926741
    Elkies28.K28Z025.datum727.translatedRoot Elkies28.K28Z025.datum728.translatedRoot Elkies28.K28Z025.datum729.translatedRoot
    Elkies28.K28Z025.datum727.exponent Elkies28.K28Z025.datum728.exponent Elkies28.K28Z025.datum729.exponent
    Elkies28.K28Z025.datum727.root Elkies28.K28Z025.datum728.root Elkies28.K28Z025.datum729.root
    73144 73145 73146
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum727 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum727 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum727 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum728 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum728 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum728 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum729 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum729 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum729 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73146, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145858) =
      [(73144, 2), (73145, 2), (73146, 2)])

/-- Fully split scalar CSR row 145859, above 927007. -/
theorem row_145859 : ordinaryPi (FullData.A.row (145859 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 927007) := ⟨Elkies28.K28Z025.datum743.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145859 : Fin 149155) 927007
    Elkies28.K28Z025.datum743.translatedRoot Elkies28.K28Z025.datum744.translatedRoot Elkies28.K28Z025.datum745.translatedRoot
    Elkies28.K28Z025.datum743.exponent Elkies28.K28Z025.datum744.exponent Elkies28.K28Z025.datum745.exponent
    Elkies28.K28Z025.datum743.root Elkies28.K28Z025.datum744.root Elkies28.K28Z025.datum745.root
    73160 73161 73162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum743 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum743 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum743 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum744 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum744 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum744 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum745 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum745 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum745 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145859) =
      [(73160, 2), (73161, 2), (73162, 2)])

/-- Fully split scalar CSR row 145860, above 927049. -/
theorem row_145860 : ordinaryPi (FullData.A.row (145860 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 927049) := ⟨Elkies28.K28Z025.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145860 : Fin 149155) 927049
    Elkies28.K28Z025.datum746.translatedRoot Elkies28.K28Z025.datum747.translatedRoot Elkies28.K28Z025.datum748.translatedRoot
    Elkies28.K28Z025.datum746.exponent Elkies28.K28Z025.datum747.exponent Elkies28.K28Z025.datum748.exponent
    Elkies28.K28Z025.datum746.root Elkies28.K28Z025.datum747.root Elkies28.K28Z025.datum748.root
    73163 73164 73165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum746 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum746 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum746 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum747 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum747 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum747 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum748 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum748 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum748 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145860) =
      [(73163, 2), (73164, 2), (73165, 2)])

/-- Fully split scalar CSR row 145861, above 927077. -/
theorem row_145861 : ordinaryPi (FullData.A.row (145861 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 927077) := ⟨Elkies28.K28Z025.datum749.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145861 : Fin 149155) 927077
    Elkies28.K28Z025.datum749.translatedRoot Elkies28.K28Z025.datum750.translatedRoot Elkies28.K28Z025.datum751.translatedRoot
    Elkies28.K28Z025.datum749.exponent Elkies28.K28Z025.datum750.exponent Elkies28.K28Z025.datum751.exponent
    Elkies28.K28Z025.datum749.root Elkies28.K28Z025.datum750.root Elkies28.K28Z025.datum751.root
    73166 73167 73168
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum749 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum749 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum749 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum750 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum750 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum750 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum751 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum751 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum751 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73168, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145861) =
      [(73166, 2), (73167, 2), (73168, 2)])

/-- Fully split scalar CSR row 145862, above 927089. -/
theorem row_145862 : ordinaryPi (FullData.A.row (145862 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 927089) := ⟨Elkies28.K28Z025.datum753.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145862 : Fin 149155) 927089
    Elkies28.K28Z025.datum753.translatedRoot Elkies28.K28Z025.datum754.translatedRoot Elkies28.K28Z025.datum755.translatedRoot
    Elkies28.K28Z025.datum753.exponent Elkies28.K28Z025.datum754.exponent Elkies28.K28Z025.datum755.exponent
    Elkies28.K28Z025.datum753.root Elkies28.K28Z025.datum754.root Elkies28.K28Z025.datum755.root
    73170 73171 73172
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum753 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum753 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum753 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum754 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum754 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum754 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum755 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum755 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum755 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73172, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145862) =
      [(73170, 2), (73171, 2), (73172, 2)])

/-- Fully split scalar CSR row 145863, above 927097. -/
theorem row_145863 : ordinaryPi (FullData.A.row (145863 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 927097) := ⟨Elkies28.K28Z025.datum756.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145863 : Fin 149155) 927097
    Elkies28.K28Z025.datum756.translatedRoot Elkies28.K28Z025.datum757.translatedRoot Elkies28.K28Z025.datum758.translatedRoot
    Elkies28.K28Z025.datum756.exponent Elkies28.K28Z025.datum757.exponent Elkies28.K28Z025.datum758.exponent
    Elkies28.K28Z025.datum756.root Elkies28.K28Z025.datum757.root Elkies28.K28Z025.datum758.root
    73173 73174 73175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum756 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum756 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum756 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum757 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum757 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum757 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum758 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum758 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum758 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145863) =
      [(73173, 2), (73174, 2), (73175, 2)])

/-- Fully split scalar CSR row 145864, above 927191. -/
theorem row_145864 : ordinaryPi (FullData.A.row (145864 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 927191) := ⟨Elkies28.K28Z025.datum762.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145864 : Fin 149155) 927191
    Elkies28.K28Z025.datum762.translatedRoot Elkies28.K28Z025.datum763.translatedRoot Elkies28.K28Z025.datum764.translatedRoot
    Elkies28.K28Z025.datum762.exponent Elkies28.K28Z025.datum763.exponent Elkies28.K28Z025.datum764.exponent
    Elkies28.K28Z025.datum762.root Elkies28.K28Z025.datum763.root Elkies28.K28Z025.datum764.root
    73179 73180 73181
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum762 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum762 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum762 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum763 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum763 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum763 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum764 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum764 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum764 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73181, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145864) =
      [(73179, 2), (73180, 2), (73181, 2)])

/-- Fully split scalar CSR row 145865, above 927313. -/
theorem row_145865 : ordinaryPi (FullData.A.row (145865 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 927313) := ⟨Elkies28.K28Z025.datum768.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145865 : Fin 149155) 927313
    Elkies28.K28Z025.datum768.translatedRoot Elkies28.K28Z025.datum769.translatedRoot Elkies28.K28Z025.datum770.translatedRoot
    Elkies28.K28Z025.datum768.exponent Elkies28.K28Z025.datum769.exponent Elkies28.K28Z025.datum770.exponent
    Elkies28.K28Z025.datum768.root Elkies28.K28Z025.datum769.root Elkies28.K28Z025.datum770.root
    73185 73186 73187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum768 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum768 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum768 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum769 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum769 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum769 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum770 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum770 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum770 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145865) =
      [(73185, 2), (73186, 2), (73187, 2)])

/-- Fully split scalar CSR row 145866, above 927397. -/
theorem row_145866 : ordinaryPi (FullData.A.row (145866 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 927397) := ⟨Elkies28.K28Z025.datum773.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145866 : Fin 149155) 927397
    Elkies28.K28Z025.datum773.translatedRoot Elkies28.K28Z025.datum774.translatedRoot Elkies28.K28Z025.datum775.translatedRoot
    Elkies28.K28Z025.datum773.exponent Elkies28.K28Z025.datum774.exponent Elkies28.K28Z025.datum775.exponent
    Elkies28.K28Z025.datum773.root Elkies28.K28Z025.datum774.root Elkies28.K28Z025.datum775.root
    73190 73191 73192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum773 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum773 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum773 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum774 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum774 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum774 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum775 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum775 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum775 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145866) =
      [(73190, 2), (73191, 2), (73192, 2)])

/-- Fully split scalar CSR row 145867, above 927497. -/
theorem row_145867 : ordinaryPi (FullData.A.row (145867 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 927497) := ⟨Elkies28.K28Z025.datum779.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145867 : Fin 149155) 927497
    Elkies28.K28Z025.datum779.translatedRoot Elkies28.K28Z025.datum780.translatedRoot Elkies28.K28Z025.datum781.translatedRoot
    Elkies28.K28Z025.datum779.exponent Elkies28.K28Z025.datum780.exponent Elkies28.K28Z025.datum781.exponent
    Elkies28.K28Z025.datum779.root Elkies28.K28Z025.datum780.root Elkies28.K28Z025.datum781.root
    73196 73197 73198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum779 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum779 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum779 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum780 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum780 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum780 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum781 ∈ Elkies28.K28C365.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum781 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum781 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145867) =
      [(73196, 2), (73197, 2), (73198, 2)])

/-- Fully split scalar CSR row 145868, above 927533. -/
theorem row_145868 : ordinaryPi (FullData.A.row (145868 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 927533) := ⟨Elkies28.K28Z025.datum783.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145868 : Fin 149155) 927533
    Elkies28.K28Z025.datum783.translatedRoot Elkies28.K28Z025.datum784.translatedRoot Elkies28.K28Z025.datum785.translatedRoot
    Elkies28.K28Z025.datum783.exponent Elkies28.K28Z025.datum784.exponent Elkies28.K28Z025.datum785.exponent
    Elkies28.K28Z025.datum783.root Elkies28.K28Z025.datum784.root Elkies28.K28Z025.datum785.root
    73200 73201 73202
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum783 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum783 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum783 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum784 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum784 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum784 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum785 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum785 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum785 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73202, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145868) =
      [(73200, 2), (73201, 2), (73202, 2)])

/-- Fully split scalar CSR row 145869, above 927643. -/
theorem row_145869 : ordinaryPi (FullData.A.row (145869 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 927643) := ⟨Elkies28.K28Z025.datum790.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145869 : Fin 149155) 927643
    Elkies28.K28Z025.datum790.translatedRoot Elkies28.K28Z025.datum791.translatedRoot Elkies28.K28Z025.datum792.translatedRoot
    Elkies28.K28Z025.datum790.exponent Elkies28.K28Z025.datum791.exponent Elkies28.K28Z025.datum792.exponent
    Elkies28.K28Z025.datum790.root Elkies28.K28Z025.datum791.root Elkies28.K28Z025.datum792.root
    73207 73208 73209
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum790 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum790 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum790 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum791 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum791 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum791 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum792 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum792 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum792 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73209, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145869) =
      [(73207, 2), (73208, 2), (73209, 2)])

/-- Fully split scalar CSR row 145870, above 927727. -/
theorem row_145870 : ordinaryPi (FullData.A.row (145870 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 927727) := ⟨Elkies28.K28Z025.datum797.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145870 : Fin 149155) 927727
    Elkies28.K28Z025.datum797.translatedRoot Elkies28.K28Z025.datum798.translatedRoot Elkies28.K28Z025.datum799.translatedRoot
    Elkies28.K28Z025.datum797.exponent Elkies28.K28Z025.datum798.exponent Elkies28.K28Z025.datum799.exponent
    Elkies28.K28Z025.datum797.root Elkies28.K28Z025.datum798.root Elkies28.K28Z025.datum799.root
    73214 73215 73216
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum797 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum797 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum797 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum798 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum798 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum798 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum799 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum799 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum799 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73216, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145870) =
      [(73214, 2), (73215, 2), (73216, 2)])

/-- Fully split scalar CSR row 145871, above 927743. -/
theorem row_145871 : ordinaryPi (FullData.A.row (145871 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 927743) := ⟨Elkies28.K28Z025.datum800.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145871 : Fin 149155) 927743
    Elkies28.K28Z025.datum800.translatedRoot Elkies28.K28Z025.datum801.translatedRoot Elkies28.K28Z025.datum802.translatedRoot
    Elkies28.K28Z025.datum800.exponent Elkies28.K28Z025.datum801.exponent Elkies28.K28Z025.datum802.exponent
    Elkies28.K28Z025.datum800.root Elkies28.K28Z025.datum801.root Elkies28.K28Z025.datum802.root
    73217 73218 73219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum800 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum800 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum800 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum801 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum801 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum801 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum802 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum802 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum802 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145871) =
      [(73217, 2), (73218, 2), (73219, 2)])

/-- Fully split scalar CSR row 145872, above 928099. -/
theorem row_145872 : ordinaryPi (FullData.A.row (145872 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 928099) := ⟨Elkies28.K28Z025.datum814.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145872 : Fin 149155) 928099
    Elkies28.K28Z025.datum814.translatedRoot Elkies28.K28Z025.datum815.translatedRoot Elkies28.K28Z025.datum816.translatedRoot
    Elkies28.K28Z025.datum814.exponent Elkies28.K28Z025.datum815.exponent Elkies28.K28Z025.datum816.exponent
    Elkies28.K28Z025.datum814.root Elkies28.K28Z025.datum815.root Elkies28.K28Z025.datum816.root
    73231 73232 73233
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum814 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum814 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum814 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum815 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum815 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum815 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum816 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum816 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum816 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73233, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145872) =
      [(73231, 2), (73232, 2), (73233, 2)])

/-- Fully split scalar CSR row 145873, above 928223. -/
theorem row_145873 : ordinaryPi (FullData.A.row (145873 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 928223) := ⟨Elkies28.K28Z025.datum820.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145873 : Fin 149155) 928223
    Elkies28.K28Z025.datum820.translatedRoot Elkies28.K28Z025.datum821.translatedRoot Elkies28.K28Z025.datum822.translatedRoot
    Elkies28.K28Z025.datum820.exponent Elkies28.K28Z025.datum821.exponent Elkies28.K28Z025.datum822.exponent
    Elkies28.K28Z025.datum820.root Elkies28.K28Z025.datum821.root Elkies28.K28Z025.datum822.root
    73237 73238 73239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum820 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum820 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum820 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum821 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum821 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum821 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum822 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum822 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum822 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145873) =
      [(73237, 2), (73238, 2), (73239, 2)])

/-- Fully split scalar CSR row 145874, above 928273. -/
theorem row_145874 : ordinaryPi (FullData.A.row (145874 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 928273) := ⟨Elkies28.K28Z025.datum825.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145874 : Fin 149155) 928273
    Elkies28.K28Z025.datum825.translatedRoot Elkies28.K28Z025.datum826.translatedRoot Elkies28.K28Z025.datum827.translatedRoot
    Elkies28.K28Z025.datum825.exponent Elkies28.K28Z025.datum826.exponent Elkies28.K28Z025.datum827.exponent
    Elkies28.K28Z025.datum825.root Elkies28.K28Z025.datum826.root Elkies28.K28Z025.datum827.root
    73242 73243 73244
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum825 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum825 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum825 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum826 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum826 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum826 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum827 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum827 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum827 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73244, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145874) =
      [(73242, 2), (73243, 2), (73244, 2)])

/-- Fully split scalar CSR row 145875, above 928409. -/
theorem row_145875 : ordinaryPi (FullData.A.row (145875 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 928409) := ⟨Elkies28.K28Z025.datum833.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145875 : Fin 149155) 928409
    Elkies28.K28Z025.datum833.translatedRoot Elkies28.K28Z025.datum834.translatedRoot Elkies28.K28Z025.datum835.translatedRoot
    Elkies28.K28Z025.datum833.exponent Elkies28.K28Z025.datum834.exponent Elkies28.K28Z025.datum835.exponent
    Elkies28.K28Z025.datum833.root Elkies28.K28Z025.datum834.root Elkies28.K28Z025.datum835.root
    73250 73251 73252
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum833 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum833 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum833 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum834 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum834 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum834 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum835 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum835 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum835 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73252, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145875) =
      [(73250, 2), (73251, 2), (73252, 2)])

/-- Fully split scalar CSR row 145876, above 928469. -/
theorem row_145876 : ordinaryPi (FullData.A.row (145876 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 928469) := ⟨Elkies28.K28Z025.datum840.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145876 : Fin 149155) 928469
    Elkies28.K28Z025.datum840.translatedRoot Elkies28.K28Z025.datum841.translatedRoot Elkies28.K28Z025.datum842.translatedRoot
    Elkies28.K28Z025.datum840.exponent Elkies28.K28Z025.datum841.exponent Elkies28.K28Z025.datum842.exponent
    Elkies28.K28Z025.datum840.root Elkies28.K28Z025.datum841.root Elkies28.K28Z025.datum842.root
    73257 73258 73259
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum840 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum840 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum840 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum841 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum841 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum841 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum842 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum842 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum842 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73259, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145876) =
      [(73257, 2), (73258, 2), (73259, 2)])

/-- Fully split scalar CSR row 145877, above 928651. -/
theorem row_145877 : ordinaryPi (FullData.A.row (145877 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 928651) := ⟨Elkies28.K28Z025.datum852.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145877 : Fin 149155) 928651
    Elkies28.K28Z025.datum852.translatedRoot Elkies28.K28Z025.datum853.translatedRoot Elkies28.K28Z025.datum854.translatedRoot
    Elkies28.K28Z025.datum852.exponent Elkies28.K28Z025.datum853.exponent Elkies28.K28Z025.datum854.exponent
    Elkies28.K28Z025.datum852.root Elkies28.K28Z025.datum853.root Elkies28.K28Z025.datum854.root
    73269 73270 73271
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum852 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum852 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum852 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum853 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum853 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum853 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum854 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum854 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum854 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73271, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145877) =
      [(73269, 2), (73270, 2), (73271, 2)])

/-- Fully split scalar CSR row 145878, above 928679. -/
theorem row_145878 : ordinaryPi (FullData.A.row (145878 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 928679) := ⟨Elkies28.K28Z025.datum855.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145878 : Fin 149155) 928679
    Elkies28.K28Z025.datum855.translatedRoot Elkies28.K28Z025.datum856.translatedRoot Elkies28.K28Z025.datum857.translatedRoot
    Elkies28.K28Z025.datum855.exponent Elkies28.K28Z025.datum856.exponent Elkies28.K28Z025.datum857.exponent
    Elkies28.K28Z025.datum855.root Elkies28.K28Z025.datum856.root Elkies28.K28Z025.datum857.root
    73272 73273 73274
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum855 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum855 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum855 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum856 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum856 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum856 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum857 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum857 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum857 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73274, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145878) =
      [(73272, 2), (73273, 2), (73274, 2)])

/-- Fully split scalar CSR row 145879, above 928699. -/
theorem row_145879 : ordinaryPi (FullData.A.row (145879 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 928699) := ⟨Elkies28.K28Z025.datum858.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145879 : Fin 149155) 928699
    Elkies28.K28Z025.datum858.translatedRoot Elkies28.K28Z025.datum859.translatedRoot Elkies28.K28Z025.datum860.translatedRoot
    Elkies28.K28Z025.datum858.exponent Elkies28.K28Z025.datum859.exponent Elkies28.K28Z025.datum860.exponent
    Elkies28.K28Z025.datum858.root Elkies28.K28Z025.datum859.root Elkies28.K28Z025.datum860.root
    73275 73276 73277
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum858 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum858 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum858 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum859 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum859 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum859 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum860 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum860 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum860 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73277, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145879) =
      [(73275, 2), (73276, 2), (73277, 2)])

/-- Fully split scalar CSR row 145880, above 928799. -/
theorem row_145880 : ordinaryPi (FullData.A.row (145880 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 928799) := ⟨Elkies28.K28Z025.datum865.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145880 : Fin 149155) 928799
    Elkies28.K28Z025.datum865.translatedRoot Elkies28.K28Z025.datum866.translatedRoot Elkies28.K28Z025.datum867.translatedRoot
    Elkies28.K28Z025.datum865.exponent Elkies28.K28Z025.datum866.exponent Elkies28.K28Z025.datum867.exponent
    Elkies28.K28Z025.datum865.root Elkies28.K28Z025.datum866.root Elkies28.K28Z025.datum867.root
    73282 73283 73284
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum865 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum865 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum865 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum866 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum866 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum866 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum867 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum867 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum867 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73284, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145880) =
      [(73282, 2), (73283, 2), (73284, 2)])

/-- Fully split scalar CSR row 145881, above 928849. -/
theorem row_145881 : ordinaryPi (FullData.A.row (145881 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 928849) := ⟨Elkies28.K28Z025.datum869.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145881 : Fin 149155) 928849
    Elkies28.K28Z025.datum869.translatedRoot Elkies28.K28Z025.datum870.translatedRoot Elkies28.K28Z025.datum871.translatedRoot
    Elkies28.K28Z025.datum869.exponent Elkies28.K28Z025.datum870.exponent Elkies28.K28Z025.datum871.exponent
    Elkies28.K28Z025.datum869.root Elkies28.K28Z025.datum870.root Elkies28.K28Z025.datum871.root
    73286 73287 73288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum869 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum869 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum869 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum870 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum870 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum870 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum871 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum871 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum871 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145881) =
      [(73286, 2), (73287, 2), (73288, 2)])

/-- Fully split scalar CSR row 145882, above 929011. -/
theorem row_145882 : ordinaryPi (FullData.A.row (145882 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 929011) := ⟨Elkies28.K28Z025.datum877.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145882 : Fin 149155) 929011
    Elkies28.K28Z025.datum877.translatedRoot Elkies28.K28Z025.datum878.translatedRoot Elkies28.K28Z025.datum879.translatedRoot
    Elkies28.K28Z025.datum877.exponent Elkies28.K28Z025.datum878.exponent Elkies28.K28Z025.datum879.exponent
    Elkies28.K28Z025.datum877.root Elkies28.K28Z025.datum878.root Elkies28.K28Z025.datum879.root
    73294 73295 73296
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum877 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum877 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum877 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum878 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum878 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum878 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum879 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum879 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum879 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73296, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145882) =
      [(73294, 2), (73295, 2), (73296, 2)])

/-- Fully split scalar CSR row 145883, above 929141. -/
theorem row_145883 : ordinaryPi (FullData.A.row (145883 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 929141) := ⟨Elkies28.K28Z025.datum885.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145883 : Fin 149155) 929141
    Elkies28.K28Z025.datum885.translatedRoot Elkies28.K28Z025.datum886.translatedRoot Elkies28.K28Z025.datum887.translatedRoot
    Elkies28.K28Z025.datum885.exponent Elkies28.K28Z025.datum886.exponent Elkies28.K28Z025.datum887.exponent
    Elkies28.K28Z025.datum885.root Elkies28.K28Z025.datum886.root Elkies28.K28Z025.datum887.root
    73302 73303 73304
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum885 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum885 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum885 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum886 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum886 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum886 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum887 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum887 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum887 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73304, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145883) =
      [(73302, 2), (73303, 2), (73304, 2)])

/-- Fully split scalar CSR row 145884, above 929171. -/
theorem row_145884 : ordinaryPi (FullData.A.row (145884 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 929171) := ⟨Elkies28.K28Z025.datum890.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145884 : Fin 149155) 929171
    Elkies28.K28Z025.datum890.translatedRoot Elkies28.K28Z025.datum891.translatedRoot Elkies28.K28Z025.datum892.translatedRoot
    Elkies28.K28Z025.datum890.exponent Elkies28.K28Z025.datum891.exponent Elkies28.K28Z025.datum892.exponent
    Elkies28.K28Z025.datum890.root Elkies28.K28Z025.datum891.root Elkies28.K28Z025.datum892.root
    73307 73308 73309
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum890 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum890 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum890 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum891 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum891 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum891 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum892 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum892 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum892 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73309, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145884) =
      [(73307, 2), (73308, 2), (73309, 2)])

/-- Fully split scalar CSR row 145885, above 929239. -/
theorem row_145885 : ordinaryPi (FullData.A.row (145885 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 929239) := ⟨Elkies28.K28Z025.datum895.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145885 : Fin 149155) 929239
    Elkies28.K28Z025.datum895.translatedRoot Elkies28.K28Z025.datum896.translatedRoot Elkies28.K28Z025.datum897.translatedRoot
    Elkies28.K28Z025.datum895.exponent Elkies28.K28Z025.datum896.exponent Elkies28.K28Z025.datum897.exponent
    Elkies28.K28Z025.datum895.root Elkies28.K28Z025.datum896.root Elkies28.K28Z025.datum897.root
    73312 73313 73314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum895 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum895 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum895 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum896 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum896 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum896 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum897 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum897 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum897 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145885) =
      [(73312, 2), (73313, 2), (73314, 2)])

/-- Fully split scalar CSR row 145886, above 929251. -/
theorem row_145886 : ordinaryPi (FullData.A.row (145886 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 929251) := ⟨Elkies28.K28Z025.datum898.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145886 : Fin 149155) 929251
    Elkies28.K28Z025.datum898.translatedRoot Elkies28.K28Z025.datum899.translatedRoot Elkies28.K28Z025.datum900.translatedRoot
    Elkies28.K28Z025.datum898.exponent Elkies28.K28Z025.datum899.exponent Elkies28.K28Z025.datum900.exponent
    Elkies28.K28Z025.datum898.root Elkies28.K28Z025.datum899.root Elkies28.K28Z025.datum900.root
    73315 73316 73317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum898 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum898 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum898 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum899 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum899 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum899 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum900 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum900 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum900 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145886) =
      [(73315, 2), (73316, 2), (73317, 2)])

/-- Fully split scalar CSR row 145887, above 929497. -/
theorem row_145887 : ordinaryPi (FullData.A.row (145887 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 929497) := ⟨Elkies28.K28Z025.datum912.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145887 : Fin 149155) 929497
    Elkies28.K28Z025.datum912.translatedRoot Elkies28.K28Z025.datum913.translatedRoot Elkies28.K28Z025.datum914.translatedRoot
    Elkies28.K28Z025.datum912.exponent Elkies28.K28Z025.datum913.exponent Elkies28.K28Z025.datum914.exponent
    Elkies28.K28Z025.datum912.root Elkies28.K28Z025.datum913.root Elkies28.K28Z025.datum914.root
    73329 73330 73331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum912 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum912 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum912 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum913 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum913 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum913 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum914 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum914 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum914 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145887) =
      [(73329, 2), (73330, 2), (73331, 2)])

/-- Fully split scalar CSR row 145888, above 929557. -/
theorem row_145888 : ordinaryPi (FullData.A.row (145888 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 929557) := ⟨Elkies28.K28Z025.datum917.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145888 : Fin 149155) 929557
    Elkies28.K28Z025.datum917.translatedRoot Elkies28.K28Z025.datum918.translatedRoot Elkies28.K28Z025.datum919.translatedRoot
    Elkies28.K28Z025.datum917.exponent Elkies28.K28Z025.datum918.exponent Elkies28.K28Z025.datum919.exponent
    Elkies28.K28Z025.datum917.root Elkies28.K28Z025.datum918.root Elkies28.K28Z025.datum919.root
    73334 73335 73336
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum917 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum917 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum917 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum918 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum918 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum918 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum919 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum919 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum919 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73336, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145888) =
      [(73334, 2), (73335, 2), (73336, 2)])

/-- Fully split scalar CSR row 145889, above 929623. -/
theorem row_145889 : ordinaryPi (FullData.A.row (145889 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 929623) := ⟨Elkies28.K28Z025.datum923.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145889 : Fin 149155) 929623
    Elkies28.K28Z025.datum923.translatedRoot Elkies28.K28Z025.datum924.translatedRoot Elkies28.K28Z025.datum925.translatedRoot
    Elkies28.K28Z025.datum923.exponent Elkies28.K28Z025.datum924.exponent Elkies28.K28Z025.datum925.exponent
    Elkies28.K28Z025.datum923.root Elkies28.K28Z025.datum924.root Elkies28.K28Z025.datum925.root
    73340 73341 73342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum923 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum923 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum923 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum924 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum924 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum924 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum925 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum925 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum925 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145889) =
      [(73340, 2), (73341, 2), (73342, 2)])

/-- Fully split scalar CSR row 145890, above 929869. -/
theorem row_145890 : ordinaryPi (FullData.A.row (145890 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 929869) := ⟨Elkies28.K28Z025.datum937.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145890 : Fin 149155) 929869
    Elkies28.K28Z025.datum937.translatedRoot Elkies28.K28Z025.datum938.translatedRoot Elkies28.K28Z025.datum939.translatedRoot
    Elkies28.K28Z025.datum937.exponent Elkies28.K28Z025.datum938.exponent Elkies28.K28Z025.datum939.exponent
    Elkies28.K28Z025.datum937.root Elkies28.K28Z025.datum938.root Elkies28.K28Z025.datum939.root
    73354 73355 73356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum937 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum937 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum937 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum938 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum938 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum938 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum939 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum939 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum939 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145890) =
      [(73354, 2), (73355, 2), (73356, 2)])

/-- Fully split scalar CSR row 145891, above 929881. -/
theorem row_145891 : ordinaryPi (FullData.A.row (145891 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 929881) := ⟨Elkies28.K28Z025.datum940.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145891 : Fin 149155) 929881
    Elkies28.K28Z025.datum940.translatedRoot Elkies28.K28Z025.datum941.translatedRoot Elkies28.K28Z025.datum942.translatedRoot
    Elkies28.K28Z025.datum940.exponent Elkies28.K28Z025.datum941.exponent Elkies28.K28Z025.datum942.exponent
    Elkies28.K28Z025.datum940.root Elkies28.K28Z025.datum941.root Elkies28.K28Z025.datum942.root
    73357 73358 73359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum940 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum940 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum940 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum941 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum941 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum941 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum942 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum942 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum942 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145891) =
      [(73357, 2), (73358, 2), (73359, 2)])

/-- Fully split scalar CSR row 145892, above 929977. -/
theorem row_145892 : ordinaryPi (FullData.A.row (145892 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 929977) := ⟨Elkies28.K28Z025.datum946.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145892 : Fin 149155) 929977
    Elkies28.K28Z025.datum946.translatedRoot Elkies28.K28Z025.datum947.translatedRoot Elkies28.K28Z025.datum948.translatedRoot
    Elkies28.K28Z025.datum946.exponent Elkies28.K28Z025.datum947.exponent Elkies28.K28Z025.datum948.exponent
    Elkies28.K28Z025.datum946.root Elkies28.K28Z025.datum947.root Elkies28.K28Z025.datum948.root
    73363 73364 73365
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum946 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum946 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum946 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum947 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum947 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum947 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum948 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum948 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum948 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73365, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145892) =
      [(73363, 2), (73364, 2), (73365, 2)])

/-- Fully split scalar CSR row 145893, above 930071. -/
theorem row_145893 : ordinaryPi (FullData.A.row (145893 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 930071) := ⟨Elkies28.K28Z025.datum951.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145893 : Fin 149155) 930071
    Elkies28.K28Z025.datum951.translatedRoot Elkies28.K28Z025.datum952.translatedRoot Elkies28.K28Z025.datum953.translatedRoot
    Elkies28.K28Z025.datum951.exponent Elkies28.K28Z025.datum952.exponent Elkies28.K28Z025.datum953.exponent
    Elkies28.K28Z025.datum951.root Elkies28.K28Z025.datum952.root Elkies28.K28Z025.datum953.root
    73368 73369 73370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum951 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum951 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum951 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum952 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum952 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum952 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum953 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum953 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum953 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145893) =
      [(73368, 2), (73369, 2), (73370, 2)])

/-- Fully split scalar CSR row 145894, above 930079. -/
theorem row_145894 : ordinaryPi (FullData.A.row (145894 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 930079) := ⟨Elkies28.K28Z025.datum956.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145894 : Fin 149155) 930079
    Elkies28.K28Z025.datum956.translatedRoot Elkies28.K28Z025.datum957.translatedRoot Elkies28.K28Z025.datum958.translatedRoot
    Elkies28.K28Z025.datum956.exponent Elkies28.K28Z025.datum957.exponent Elkies28.K28Z025.datum958.exponent
    Elkies28.K28Z025.datum956.root Elkies28.K28Z025.datum957.root Elkies28.K28Z025.datum958.root
    73373 73374 73375
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum956 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum956 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum956 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum957 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum957 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum957 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum958 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum958 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum958 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73375, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145894) =
      [(73373, 2), (73374, 2), (73375, 2)])

/-- Fully split scalar CSR row 145895, above 930173. -/
theorem row_145895 : ordinaryPi (FullData.A.row (145895 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 930173) := ⟨Elkies28.K28Z025.datum962.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145895 : Fin 149155) 930173
    Elkies28.K28Z025.datum962.translatedRoot Elkies28.K28Z025.datum963.translatedRoot Elkies28.K28Z025.datum964.translatedRoot
    Elkies28.K28Z025.datum962.exponent Elkies28.K28Z025.datum963.exponent Elkies28.K28Z025.datum964.exponent
    Elkies28.K28Z025.datum962.root Elkies28.K28Z025.datum963.root Elkies28.K28Z025.datum964.root
    73379 73380 73381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum962 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum962 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum962 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum963 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum963 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum963 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum964 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum964 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum964 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145895) =
      [(73379, 2), (73380, 2), (73381, 2)])

/-- Fully split scalar CSR row 145896, above 930287. -/
theorem row_145896 : ordinaryPi (FullData.A.row (145896 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 930287) := ⟨Elkies28.K28Z025.datum973.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145896 : Fin 149155) 930287
    Elkies28.K28Z025.datum973.translatedRoot Elkies28.K28Z025.datum974.translatedRoot Elkies28.K28Z025.datum975.translatedRoot
    Elkies28.K28Z025.datum973.exponent Elkies28.K28Z025.datum974.exponent Elkies28.K28Z025.datum975.exponent
    Elkies28.K28Z025.datum973.root Elkies28.K28Z025.datum974.root Elkies28.K28Z025.datum975.root
    73390 73391 73392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum973 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum973 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum973 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum974 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum974 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum974 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum975 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum975 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum975 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145896) =
      [(73390, 2), (73391, 2), (73392, 2)])

/-- Fully split scalar CSR row 145897, above 930379. -/
theorem row_145897 : ordinaryPi (FullData.A.row (145897 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 930379) := ⟨Elkies28.K28Z025.datum977.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145897 : Fin 149155) 930379
    Elkies28.K28Z025.datum977.translatedRoot Elkies28.K28Z025.datum978.translatedRoot Elkies28.K28Z025.datum979.translatedRoot
    Elkies28.K28Z025.datum977.exponent Elkies28.K28Z025.datum978.exponent Elkies28.K28Z025.datum979.exponent
    Elkies28.K28Z025.datum977.root Elkies28.K28Z025.datum978.root Elkies28.K28Z025.datum979.root
    73394 73395 73396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum977 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum977 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum977 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum978 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum978 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum978 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum979 ∈ Elkies28.K28C366.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum979 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum979 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145897) =
      [(73394, 2), (73395, 2), (73396, 2)])

/-- Fully split scalar CSR row 145898, above 930637. -/
theorem row_145898 : ordinaryPi (FullData.A.row (145898 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 930637) := ⟨Elkies28.K28Z025.datum990.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145898 : Fin 149155) 930637
    Elkies28.K28Z025.datum990.translatedRoot Elkies28.K28Z025.datum991.translatedRoot Elkies28.K28Z025.datum992.translatedRoot
    Elkies28.K28Z025.datum990.exponent Elkies28.K28Z025.datum991.exponent Elkies28.K28Z025.datum992.exponent
    Elkies28.K28Z025.datum990.root Elkies28.K28Z025.datum991.root Elkies28.K28Z025.datum992.root
    73407 73408 73409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum990 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum990 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum990 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum991 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum991 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum991 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum992 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum992 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum992 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145898) =
      [(73407, 2), (73408, 2), (73409, 2)])

/-- Fully split scalar CSR row 145899, above 930653. -/
theorem row_145899 : ordinaryPi (FullData.A.row (145899 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 930653) := ⟨Elkies28.K28Z025.datum993.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145899 : Fin 149155) 930653
    Elkies28.K28Z025.datum993.translatedRoot Elkies28.K28Z025.datum994.translatedRoot Elkies28.K28Z025.datum995.translatedRoot
    Elkies28.K28Z025.datum993.exponent Elkies28.K28Z025.datum994.exponent Elkies28.K28Z025.datum995.exponent
    Elkies28.K28Z025.datum993.root Elkies28.K28Z025.datum994.root Elkies28.K28Z025.datum995.root
    73410 73411 73412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum993 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum993 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum993 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum994 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum994 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum994 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum995 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum995 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum995 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145899) =
      [(73410, 2), (73411, 2), (73412, 2)])

/-- Fully split scalar CSR row 145900, above 930667. -/
theorem row_145900 : ordinaryPi (FullData.A.row (145900 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 930667) := ⟨Elkies28.K28Z025.datum996.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145900 : Fin 149155) 930667
    Elkies28.K28Z025.datum996.translatedRoot Elkies28.K28Z025.datum997.translatedRoot Elkies28.K28Z025.datum998.translatedRoot
    Elkies28.K28Z025.datum996.exponent Elkies28.K28Z025.datum997.exponent Elkies28.K28Z025.datum998.exponent
    Elkies28.K28Z025.datum996.root Elkies28.K28Z025.datum997.root Elkies28.K28Z025.datum998.root
    73413 73414 73415
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum996 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum996 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum996 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum997 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum997 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum997 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum998 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum998 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum998 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73415, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145900) =
      [(73413, 2), (73414, 2), (73415, 2)])

/-- Fully split scalar CSR row 145901, above 930773. -/
theorem row_145901 : ordinaryPi (FullData.A.row (145901 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 930773) := ⟨Elkies28.K28Z026.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145901 : Fin 149155) 930773
    Elkies28.K28Z026.datum003.translatedRoot Elkies28.K28Z026.datum004.translatedRoot Elkies28.K28Z026.datum005.translatedRoot
    Elkies28.K28Z026.datum003.exponent Elkies28.K28Z026.datum004.exponent Elkies28.K28Z026.datum005.exponent
    Elkies28.K28Z026.datum003.root Elkies28.K28Z026.datum004.root Elkies28.K28Z026.datum005.root
    73420 73421 73422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum003 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum003 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum003 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum004 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum004 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum004 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum005 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum005 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum005 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145901) =
      [(73420, 2), (73421, 2), (73422, 2)])

/-- Fully split scalar CSR row 145902, above 930817. -/
theorem row_145902 : ordinaryPi (FullData.A.row (145902 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 930817) := ⟨Elkies28.K28Z026.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145902 : Fin 149155) 930817
    Elkies28.K28Z026.datum007.translatedRoot Elkies28.K28Z026.datum008.translatedRoot Elkies28.K28Z026.datum009.translatedRoot
    Elkies28.K28Z026.datum007.exponent Elkies28.K28Z026.datum008.exponent Elkies28.K28Z026.datum009.exponent
    Elkies28.K28Z026.datum007.root Elkies28.K28Z026.datum008.root Elkies28.K28Z026.datum009.root
    73424 73425 73426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum007 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum007 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum007 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum008 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum008 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum008 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum009 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum009 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum009 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145902) =
      [(73424, 2), (73425, 2), (73426, 2)])

/-- Fully split scalar CSR row 145903, above 930863. -/
theorem row_145903 : ordinaryPi (FullData.A.row (145903 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 930863) := ⟨Elkies28.K28Z026.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145903 : Fin 149155) 930863
    Elkies28.K28Z026.datum012.translatedRoot Elkies28.K28Z026.datum013.translatedRoot Elkies28.K28Z026.datum014.translatedRoot
    Elkies28.K28Z026.datum012.exponent Elkies28.K28Z026.datum013.exponent Elkies28.K28Z026.datum014.exponent
    Elkies28.K28Z026.datum012.root Elkies28.K28Z026.datum013.root Elkies28.K28Z026.datum014.root
    73429 73430 73431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum012 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum012 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum012 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum013 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum013 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum013 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum014 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum014 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum014 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145903) =
      [(73429, 2), (73430, 2), (73431, 2)])

/-- Fully split scalar CSR row 145904, above 931153. -/
theorem row_145904 : ordinaryPi (FullData.A.row (145904 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 931153) := ⟨Elkies28.K28Z026.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145904 : Fin 149155) 931153
    Elkies28.K28Z026.datum026.translatedRoot Elkies28.K28Z026.datum027.translatedRoot Elkies28.K28Z026.datum028.translatedRoot
    Elkies28.K28Z026.datum026.exponent Elkies28.K28Z026.datum027.exponent Elkies28.K28Z026.datum028.exponent
    Elkies28.K28Z026.datum026.root Elkies28.K28Z026.datum027.root Elkies28.K28Z026.datum028.root
    73443 73444 73445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum026 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum026 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum026 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum027 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum027 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum027 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum028 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum028 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum028 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145904) =
      [(73443, 2), (73444, 2), (73445, 2)])

/-- Fully split scalar CSR row 145905, above 931213. -/
theorem row_145905 : ordinaryPi (FullData.A.row (145905 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 931213) := ⟨Elkies28.K28Z026.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145905 : Fin 149155) 931213
    Elkies28.K28Z026.datum032.translatedRoot Elkies28.K28Z026.datum033.translatedRoot Elkies28.K28Z026.datum034.translatedRoot
    Elkies28.K28Z026.datum032.exponent Elkies28.K28Z026.datum033.exponent Elkies28.K28Z026.datum034.exponent
    Elkies28.K28Z026.datum032.root Elkies28.K28Z026.datum033.root Elkies28.K28Z026.datum034.root
    73449 73450 73451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum032 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum032 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum032 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum033 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum033 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum033 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum034 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum034 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum034 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145905) =
      [(73449, 2), (73450, 2), (73451, 2)])

/-- Fully split scalar CSR row 145906, above 931313. -/
theorem row_145906 : ordinaryPi (FullData.A.row (145906 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 931313) := ⟨Elkies28.K28Z026.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145906 : Fin 149155) 931313
    Elkies28.K28Z026.datum039.translatedRoot Elkies28.K28Z026.datum040.translatedRoot Elkies28.K28Z026.datum041.translatedRoot
    Elkies28.K28Z026.datum039.exponent Elkies28.K28Z026.datum040.exponent Elkies28.K28Z026.datum041.exponent
    Elkies28.K28Z026.datum039.root Elkies28.K28Z026.datum040.root Elkies28.K28Z026.datum041.root
    73456 73457 73458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum039 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum039 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum039 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum040 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum040 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum040 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum041 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum041 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum041 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145906) =
      [(73456, 2), (73457, 2), (73458, 2)])

/-- Fully split scalar CSR row 145907, above 931417. -/
theorem row_145907 : ordinaryPi (FullData.A.row (145907 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 931417) := ⟨Elkies28.K28Z026.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145907 : Fin 149155) 931417
    Elkies28.K28Z026.datum045.translatedRoot Elkies28.K28Z026.datum046.translatedRoot Elkies28.K28Z026.datum047.translatedRoot
    Elkies28.K28Z026.datum045.exponent Elkies28.K28Z026.datum046.exponent Elkies28.K28Z026.datum047.exponent
    Elkies28.K28Z026.datum045.root Elkies28.K28Z026.datum046.root Elkies28.K28Z026.datum047.root
    73462 73463 73464
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum045 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum045 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum045 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum046 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum046 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum046 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum047 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum047 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum047 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73464, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145907) =
      [(73462, 2), (73463, 2), (73464, 2)])

/-- Fully split scalar CSR row 145908, above 931639. -/
theorem row_145908 : ordinaryPi (FullData.A.row (145908 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 931639) := ⟨Elkies28.K28Z026.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145908 : Fin 149155) 931639
    Elkies28.K28Z026.datum057.translatedRoot Elkies28.K28Z026.datum058.translatedRoot Elkies28.K28Z026.datum059.translatedRoot
    Elkies28.K28Z026.datum057.exponent Elkies28.K28Z026.datum058.exponent Elkies28.K28Z026.datum059.exponent
    Elkies28.K28Z026.datum057.root Elkies28.K28Z026.datum058.root Elkies28.K28Z026.datum059.root
    73474 73475 73476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum057 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum057 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum057 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum058 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum058 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum058 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum059 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum059 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum059 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145908) =
      [(73474, 2), (73475, 2), (73476, 2)])

/-- Fully split scalar CSR row 145909, above 931727. -/
theorem row_145909 : ordinaryPi (FullData.A.row (145909 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 931727) := ⟨Elkies28.K28Z026.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145909 : Fin 149155) 931727
    Elkies28.K28Z026.datum061.translatedRoot Elkies28.K28Z026.datum062.translatedRoot Elkies28.K28Z026.datum063.translatedRoot
    Elkies28.K28Z026.datum061.exponent Elkies28.K28Z026.datum062.exponent Elkies28.K28Z026.datum063.exponent
    Elkies28.K28Z026.datum061.root Elkies28.K28Z026.datum062.root Elkies28.K28Z026.datum063.root
    73478 73479 73480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum061 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum061 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum061 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum062 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum062 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum062 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum063 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum063 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum063 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145909) =
      [(73478, 2), (73479, 2), (73480, 2)])

/-- Fully split scalar CSR row 145910, above 931739. -/
theorem row_145910 : ordinaryPi (FullData.A.row (145910 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 931739) := ⟨Elkies28.K28Z026.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145910 : Fin 149155) 931739
    Elkies28.K28Z026.datum065.translatedRoot Elkies28.K28Z026.datum066.translatedRoot Elkies28.K28Z026.datum067.translatedRoot
    Elkies28.K28Z026.datum065.exponent Elkies28.K28Z026.datum066.exponent Elkies28.K28Z026.datum067.exponent
    Elkies28.K28Z026.datum065.root Elkies28.K28Z026.datum066.root Elkies28.K28Z026.datum067.root
    73482 73483 73484
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum065 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum065 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum065 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum066 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum066 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum066 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum067 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum067 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum067 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73484, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145910) =
      [(73482, 2), (73483, 2), (73484, 2)])

/-- Fully split scalar CSR row 145911, above 931757. -/
theorem row_145911 : ordinaryPi (FullData.A.row (145911 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 931757) := ⟨Elkies28.K28Z026.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145911 : Fin 149155) 931757
    Elkies28.K28Z026.datum070.translatedRoot Elkies28.K28Z026.datum071.translatedRoot Elkies28.K28Z026.datum072.translatedRoot
    Elkies28.K28Z026.datum070.exponent Elkies28.K28Z026.datum071.exponent Elkies28.K28Z026.datum072.exponent
    Elkies28.K28Z026.datum070.root Elkies28.K28Z026.datum071.root Elkies28.K28Z026.datum072.root
    73487 73488 73489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum070 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum070 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum070 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum071 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum071 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum071 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum072 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum072 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum072 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145911) =
      [(73487, 2), (73488, 2), (73489, 2)])

/-- Fully split scalar CSR row 145912, above 931849. -/
theorem row_145912 : ordinaryPi (FullData.A.row (145912 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 931849) := ⟨Elkies28.K28Z026.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145912 : Fin 149155) 931849
    Elkies28.K28Z026.datum075.translatedRoot Elkies28.K28Z026.datum076.translatedRoot Elkies28.K28Z026.datum077.translatedRoot
    Elkies28.K28Z026.datum075.exponent Elkies28.K28Z026.datum076.exponent Elkies28.K28Z026.datum077.exponent
    Elkies28.K28Z026.datum075.root Elkies28.K28Z026.datum076.root Elkies28.K28Z026.datum077.root
    73492 73493 73494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum075 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum075 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum075 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum076 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum076 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum076 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum077 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum077 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum077 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145912) =
      [(73492, 2), (73493, 2), (73494, 2)])

/-- Fully split scalar CSR row 145913, above 931859. -/
theorem row_145913 : ordinaryPi (FullData.A.row (145913 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 931859) := ⟨Elkies28.K28Z026.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145913 : Fin 149155) 931859
    Elkies28.K28Z026.datum078.translatedRoot Elkies28.K28Z026.datum079.translatedRoot Elkies28.K28Z026.datum080.translatedRoot
    Elkies28.K28Z026.datum078.exponent Elkies28.K28Z026.datum079.exponent Elkies28.K28Z026.datum080.exponent
    Elkies28.K28Z026.datum078.root Elkies28.K28Z026.datum079.root Elkies28.K28Z026.datum080.root
    73495 73496 73497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum078 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum078 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum078 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum079 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum079 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum079 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum080 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum080 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum080 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145913) =
      [(73495, 2), (73496, 2), (73497, 2)])

/-- Fully split scalar CSR row 145914, above 931873. -/
theorem row_145914 : ordinaryPi (FullData.A.row (145914 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 931873) := ⟨Elkies28.K28Z026.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145914 : Fin 149155) 931873
    Elkies28.K28Z026.datum081.translatedRoot Elkies28.K28Z026.datum082.translatedRoot Elkies28.K28Z026.datum083.translatedRoot
    Elkies28.K28Z026.datum081.exponent Elkies28.K28Z026.datum082.exponent Elkies28.K28Z026.datum083.exponent
    Elkies28.K28Z026.datum081.root Elkies28.K28Z026.datum082.root Elkies28.K28Z026.datum083.root
    73498 73499 73500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum081 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum081 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum081 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum082 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum082 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum082 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum083 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum083 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum083 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145914) =
      [(73498, 2), (73499, 2), (73500, 2)])

/-- Fully split scalar CSR row 145915, above 931883. -/
theorem row_145915 : ordinaryPi (FullData.A.row (145915 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 931883) := ⟨Elkies28.K28Z026.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145915 : Fin 149155) 931883
    Elkies28.K28Z026.datum085.translatedRoot Elkies28.K28Z026.datum086.translatedRoot Elkies28.K28Z026.datum087.translatedRoot
    Elkies28.K28Z026.datum085.exponent Elkies28.K28Z026.datum086.exponent Elkies28.K28Z026.datum087.exponent
    Elkies28.K28Z026.datum085.root Elkies28.K28Z026.datum086.root Elkies28.K28Z026.datum087.root
    73502 73503 73504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum085 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum085 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum085 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum086 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum086 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum086 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum087 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum087 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum087 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145915) =
      [(73502, 2), (73503, 2), (73504, 2)])

/-- Fully split scalar CSR row 145916, above 931949. -/
theorem row_145916 : ordinaryPi (FullData.A.row (145916 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 931949) := ⟨Elkies28.K28Z026.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145916 : Fin 149155) 931949
    Elkies28.K28Z026.datum093.translatedRoot Elkies28.K28Z026.datum094.translatedRoot Elkies28.K28Z026.datum095.translatedRoot
    Elkies28.K28Z026.datum093.exponent Elkies28.K28Z026.datum094.exponent Elkies28.K28Z026.datum095.exponent
    Elkies28.K28Z026.datum093.root Elkies28.K28Z026.datum094.root Elkies28.K28Z026.datum095.root
    73510 73511 73512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum093 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum093 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum093 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum094 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum094 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum094 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum095 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum095 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum095 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145916) =
      [(73510, 2), (73511, 2), (73512, 2)])

/-- Fully split scalar CSR row 145917, above 932039. -/
theorem row_145917 : ordinaryPi (FullData.A.row (145917 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 932039) := ⟨Elkies28.K28Z026.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145917 : Fin 149155) 932039
    Elkies28.K28Z026.datum100.translatedRoot Elkies28.K28Z026.datum101.translatedRoot Elkies28.K28Z026.datum102.translatedRoot
    Elkies28.K28Z026.datum100.exponent Elkies28.K28Z026.datum101.exponent Elkies28.K28Z026.datum102.exponent
    Elkies28.K28Z026.datum100.root Elkies28.K28Z026.datum101.root Elkies28.K28Z026.datum102.root
    73517 73518 73519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum100 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum100 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum100 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum101 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum101 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum101 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum102 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum102 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum102 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145917) =
      [(73517, 2), (73518, 2), (73519, 2)])

/-- Fully split scalar CSR row 145918, above 932203. -/
theorem row_145918 : ordinaryPi (FullData.A.row (145918 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 932203) := ⟨Elkies28.K28Z026.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145918 : Fin 149155) 932203
    Elkies28.K28Z026.datum110.translatedRoot Elkies28.K28Z026.datum111.translatedRoot Elkies28.K28Z026.datum112.translatedRoot
    Elkies28.K28Z026.datum110.exponent Elkies28.K28Z026.datum111.exponent Elkies28.K28Z026.datum112.exponent
    Elkies28.K28Z026.datum110.root Elkies28.K28Z026.datum111.root Elkies28.K28Z026.datum112.root
    73527 73528 73529
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum110 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum110 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum110 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum111 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum111 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum111 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum112 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum112 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum112 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73529, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145918) =
      [(73527, 2), (73528, 2), (73529, 2)])

/-- Fully split scalar CSR row 145919, above 932209. -/
theorem row_145919 : ordinaryPi (FullData.A.row (145919 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 932209) := ⟨Elkies28.K28Z026.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145919 : Fin 149155) 932209
    Elkies28.K28Z026.datum114.translatedRoot Elkies28.K28Z026.datum115.translatedRoot Elkies28.K28Z026.datum116.translatedRoot
    Elkies28.K28Z026.datum114.exponent Elkies28.K28Z026.datum115.exponent Elkies28.K28Z026.datum116.exponent
    Elkies28.K28Z026.datum114.root Elkies28.K28Z026.datum115.root Elkies28.K28Z026.datum116.root
    73531 73532 73533
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum114 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum114 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum114 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum115 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum115 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum115 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum116 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum116 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum116 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73533, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145919) =
      [(73531, 2), (73532, 2), (73533, 2)])

/-- Fully split scalar CSR row 145920, above 932317. -/
theorem row_145920 : ordinaryPi (FullData.A.row (145920 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 932317) := ⟨Elkies28.K28Z026.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145920 : Fin 149155) 932317
    Elkies28.K28Z026.datum121.translatedRoot Elkies28.K28Z026.datum122.translatedRoot Elkies28.K28Z026.datum123.translatedRoot
    Elkies28.K28Z026.datum121.exponent Elkies28.K28Z026.datum122.exponent Elkies28.K28Z026.datum123.exponent
    Elkies28.K28Z026.datum121.root Elkies28.K28Z026.datum122.root Elkies28.K28Z026.datum123.root
    73538 73539 73540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum121 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum121 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum121 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum122 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum122 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum122 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum123 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum123 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum123 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145920) =
      [(73538, 2), (73539, 2), (73540, 2)])

/-- Fully split scalar CSR row 145921, above 932353. -/
theorem row_145921 : ordinaryPi (FullData.A.row (145921 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 932353) := ⟨Elkies28.K28Z026.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145921 : Fin 149155) 932353
    Elkies28.K28Z026.datum124.translatedRoot Elkies28.K28Z026.datum125.translatedRoot Elkies28.K28Z026.datum126.translatedRoot
    Elkies28.K28Z026.datum124.exponent Elkies28.K28Z026.datum125.exponent Elkies28.K28Z026.datum126.exponent
    Elkies28.K28Z026.datum124.root Elkies28.K28Z026.datum125.root Elkies28.K28Z026.datum126.root
    73541 73542 73543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum124 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum124 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum124 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum125 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum125 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum125 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum126 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum126 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum126 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145921) =
      [(73541, 2), (73542, 2), (73543, 2)])

/-- Fully split scalar CSR row 145922, above 932471. -/
theorem row_145922 : ordinaryPi (FullData.A.row (145922 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 932471) := ⟨Elkies28.K28Z026.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145922 : Fin 149155) 932471
    Elkies28.K28Z026.datum130.translatedRoot Elkies28.K28Z026.datum131.translatedRoot Elkies28.K28Z026.datum132.translatedRoot
    Elkies28.K28Z026.datum130.exponent Elkies28.K28Z026.datum131.exponent Elkies28.K28Z026.datum132.exponent
    Elkies28.K28Z026.datum130.root Elkies28.K28Z026.datum131.root Elkies28.K28Z026.datum132.root
    73547 73548 73549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum130 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum130 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum130 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum131 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum131 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum131 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum132 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum132 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum132 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145922) =
      [(73547, 2), (73548, 2), (73549, 2)])

/-- Fully split scalar CSR row 145923, above 932513. -/
theorem row_145923 : ordinaryPi (FullData.A.row (145923 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 932513) := ⟨Elkies28.K28Z026.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145923 : Fin 149155) 932513
    Elkies28.K28Z026.datum134.translatedRoot Elkies28.K28Z026.datum135.translatedRoot Elkies28.K28Z026.datum136.translatedRoot
    Elkies28.K28Z026.datum134.exponent Elkies28.K28Z026.datum135.exponent Elkies28.K28Z026.datum136.exponent
    Elkies28.K28Z026.datum134.root Elkies28.K28Z026.datum135.root Elkies28.K28Z026.datum136.root
    73551 73552 73553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum134 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum134 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum134 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum135 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum135 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum135 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum136 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum136 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum136 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145923) =
      [(73551, 2), (73552, 2), (73553, 2)])

/-- Fully split scalar CSR row 145924, above 932521. -/
theorem row_145924 : ordinaryPi (FullData.A.row (145924 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 932521) := ⟨Elkies28.K28Z026.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145924 : Fin 149155) 932521
    Elkies28.K28Z026.datum137.translatedRoot Elkies28.K28Z026.datum138.translatedRoot Elkies28.K28Z026.datum139.translatedRoot
    Elkies28.K28Z026.datum137.exponent Elkies28.K28Z026.datum138.exponent Elkies28.K28Z026.datum139.exponent
    Elkies28.K28Z026.datum137.root Elkies28.K28Z026.datum138.root Elkies28.K28Z026.datum139.root
    73554 73555 73556
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum137 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum137 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum137 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum138 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum138 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum138 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum139 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum139 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum139 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73556, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145924) =
      [(73554, 2), (73555, 2), (73556, 2)])

/-- Fully split scalar CSR row 145925, above 932609. -/
theorem row_145925 : ordinaryPi (FullData.A.row (145925 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 932609) := ⟨Elkies28.K28Z026.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145925 : Fin 149155) 932609
    Elkies28.K28Z026.datum146.translatedRoot Elkies28.K28Z026.datum147.translatedRoot Elkies28.K28Z026.datum148.translatedRoot
    Elkies28.K28Z026.datum146.exponent Elkies28.K28Z026.datum147.exponent Elkies28.K28Z026.datum148.exponent
    Elkies28.K28Z026.datum146.root Elkies28.K28Z026.datum147.root Elkies28.K28Z026.datum148.root
    73563 73564 73565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum146 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum146 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum146 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum147 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum147 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum147 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum148 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum148 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum148 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145925) =
      [(73563, 2), (73564, 2), (73565, 2)])

/-- Fully split scalar CSR row 145926, above 932779. -/
theorem row_145926 : ordinaryPi (FullData.A.row (145926 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 932779) := ⟨Elkies28.K28Z026.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145926 : Fin 149155) 932779
    Elkies28.K28Z026.datum154.translatedRoot Elkies28.K28Z026.datum155.translatedRoot Elkies28.K28Z026.datum156.translatedRoot
    Elkies28.K28Z026.datum154.exponent Elkies28.K28Z026.datum155.exponent Elkies28.K28Z026.datum156.exponent
    Elkies28.K28Z026.datum154.root Elkies28.K28Z026.datum155.root Elkies28.K28Z026.datum156.root
    73571 73572 73573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum154 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum154 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum154 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum155 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum155 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum155 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum156 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum156 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum156 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145926) =
      [(73571, 2), (73572, 2), (73573, 2)])

/-- Fully split scalar CSR row 145927, above 932819. -/
theorem row_145927 : ordinaryPi (FullData.A.row (145927 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 932819) := ⟨Elkies28.K28Z026.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145927 : Fin 149155) 932819
    Elkies28.K28Z026.datum158.translatedRoot Elkies28.K28Z026.datum159.translatedRoot Elkies28.K28Z026.datum160.translatedRoot
    Elkies28.K28Z026.datum158.exponent Elkies28.K28Z026.datum159.exponent Elkies28.K28Z026.datum160.exponent
    Elkies28.K28Z026.datum158.root Elkies28.K28Z026.datum159.root Elkies28.K28Z026.datum160.root
    73575 73576 73577
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum158 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum158 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum158 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum159 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum159 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum159 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum160 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum160 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum160 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73577, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145927) =
      [(73575, 2), (73576, 2), (73577, 2)])

/-- Fully split scalar CSR row 145928, above 932923. -/
theorem row_145928 : ordinaryPi (FullData.A.row (145928 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 932923) := ⟨Elkies28.K28Z026.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145928 : Fin 149155) 932923
    Elkies28.K28Z026.datum163.translatedRoot Elkies28.K28Z026.datum164.translatedRoot Elkies28.K28Z026.datum165.translatedRoot
    Elkies28.K28Z026.datum163.exponent Elkies28.K28Z026.datum164.exponent Elkies28.K28Z026.datum165.exponent
    Elkies28.K28Z026.datum163.root Elkies28.K28Z026.datum164.root Elkies28.K28Z026.datum165.root
    73580 73581 73582
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum163 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum163 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum163 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum164 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum164 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum164 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum165 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum165 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum165 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73582, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145928) =
      [(73580, 2), (73581, 2), (73582, 2)])

/-- Fully split scalar CSR row 145929, above 933059. -/
theorem row_145929 : ordinaryPi (FullData.A.row (145929 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933059) := ⟨Elkies28.K28Z026.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145929 : Fin 149155) 933059
    Elkies28.K28Z026.datum174.translatedRoot Elkies28.K28Z026.datum175.translatedRoot Elkies28.K28Z026.datum176.translatedRoot
    Elkies28.K28Z026.datum174.exponent Elkies28.K28Z026.datum175.exponent Elkies28.K28Z026.datum176.exponent
    Elkies28.K28Z026.datum174.root Elkies28.K28Z026.datum175.root Elkies28.K28Z026.datum176.root
    73591 73592 73593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum174 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum174 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum174 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum175 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum175 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum175 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum176 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum176 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum176 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145929) =
      [(73591, 2), (73592, 2), (73593, 2)])

/-- Fully split scalar CSR row 145930, above 933157. -/
theorem row_145930 : ordinaryPi (FullData.A.row (145930 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933157) := ⟨Elkies28.K28Z026.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145930 : Fin 149155) 933157
    Elkies28.K28Z026.datum181.translatedRoot Elkies28.K28Z026.datum182.translatedRoot Elkies28.K28Z026.datum183.translatedRoot
    Elkies28.K28Z026.datum181.exponent Elkies28.K28Z026.datum182.exponent Elkies28.K28Z026.datum183.exponent
    Elkies28.K28Z026.datum181.root Elkies28.K28Z026.datum182.root Elkies28.K28Z026.datum183.root
    73598 73599 73600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum181 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum181 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum181 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum182 ∈ Elkies28.K28C367.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum182 ∈ Elkies28.K28T00N045.rawData := by
        rw [Elkies28.K28T00N045.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum182 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum183 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum183 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum183 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145930) =
      [(73598, 2), (73599, 2), (73600, 2)])

/-- Fully split scalar CSR row 145931, above 933209. -/
theorem row_145931 : ordinaryPi (FullData.A.row (145931 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933209) := ⟨Elkies28.K28Z026.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145931 : Fin 149155) 933209
    Elkies28.K28Z026.datum186.translatedRoot Elkies28.K28Z026.datum187.translatedRoot Elkies28.K28Z026.datum188.translatedRoot
    Elkies28.K28Z026.datum186.exponent Elkies28.K28Z026.datum187.exponent Elkies28.K28Z026.datum188.exponent
    Elkies28.K28Z026.datum186.root Elkies28.K28Z026.datum187.root Elkies28.K28Z026.datum188.root
    73603 73604 73605
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum186 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum186 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum186 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum187 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum187 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum187 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum188 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum188 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum188 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73605, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145931) =
      [(73603, 2), (73604, 2), (73605, 2)])

/-- Fully split scalar CSR row 145932, above 933217. -/
theorem row_145932 : ordinaryPi (FullData.A.row (145932 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933217) := ⟨Elkies28.K28Z026.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145932 : Fin 149155) 933217
    Elkies28.K28Z026.datum189.translatedRoot Elkies28.K28Z026.datum190.translatedRoot Elkies28.K28Z026.datum191.translatedRoot
    Elkies28.K28Z026.datum189.exponent Elkies28.K28Z026.datum190.exponent Elkies28.K28Z026.datum191.exponent
    Elkies28.K28Z026.datum189.root Elkies28.K28Z026.datum190.root Elkies28.K28Z026.datum191.root
    73606 73607 73608
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum189 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum189 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum189 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum190 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum190 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum190 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum191 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum191 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum191 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73608, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145932) =
      [(73606, 2), (73607, 2), (73608, 2)])

/-- Fully split scalar CSR row 145933, above 933221. -/
theorem row_145933 : ordinaryPi (FullData.A.row (145933 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933221) := ⟨Elkies28.K28Z026.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145933 : Fin 149155) 933221
    Elkies28.K28Z026.datum192.translatedRoot Elkies28.K28Z026.datum193.translatedRoot Elkies28.K28Z026.datum194.translatedRoot
    Elkies28.K28Z026.datum192.exponent Elkies28.K28Z026.datum193.exponent Elkies28.K28Z026.datum194.exponent
    Elkies28.K28Z026.datum192.root Elkies28.K28Z026.datum193.root Elkies28.K28Z026.datum194.root
    73609 73610 73611
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum192 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum192 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum192 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum193 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum193 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum193 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum194 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum194 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum194 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73611, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145933) =
      [(73609, 2), (73610, 2), (73611, 2)])

/-- Fully split scalar CSR row 145934, above 933263. -/
theorem row_145934 : ordinaryPi (FullData.A.row (145934 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933263) := ⟨Elkies28.K28Z026.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145934 : Fin 149155) 933263
    Elkies28.K28Z026.datum196.translatedRoot Elkies28.K28Z026.datum197.translatedRoot Elkies28.K28Z026.datum198.translatedRoot
    Elkies28.K28Z026.datum196.exponent Elkies28.K28Z026.datum197.exponent Elkies28.K28Z026.datum198.exponent
    Elkies28.K28Z026.datum196.root Elkies28.K28Z026.datum197.root Elkies28.K28Z026.datum198.root
    73613 73614 73615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum196 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum196 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum196 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum197 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum197 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum197 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum198 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum198 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum198 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145934) =
      [(73613, 2), (73614, 2), (73615, 2)])

/-- Fully split scalar CSR row 145935, above 933313. -/
theorem row_145935 : ordinaryPi (FullData.A.row (145935 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933313) := ⟨Elkies28.K28Z026.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145935 : Fin 149155) 933313
    Elkies28.K28Z026.datum201.translatedRoot Elkies28.K28Z026.datum202.translatedRoot Elkies28.K28Z026.datum203.translatedRoot
    Elkies28.K28Z026.datum201.exponent Elkies28.K28Z026.datum202.exponent Elkies28.K28Z026.datum203.exponent
    Elkies28.K28Z026.datum201.root Elkies28.K28Z026.datum202.root Elkies28.K28Z026.datum203.root
    73618 73619 73620
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum201 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum201 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum201 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum202 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum202 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum202 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum203 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum203 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum203 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73620, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145935) =
      [(73618, 2), (73619, 2), (73620, 2)])

/-- Fully split scalar CSR row 145936, above 933389. -/
theorem row_145936 : ordinaryPi (FullData.A.row (145936 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933389) := ⟨Elkies28.K28Z026.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145936 : Fin 149155) 933389
    Elkies28.K28Z026.datum206.translatedRoot Elkies28.K28Z026.datum207.translatedRoot Elkies28.K28Z026.datum208.translatedRoot
    Elkies28.K28Z026.datum206.exponent Elkies28.K28Z026.datum207.exponent Elkies28.K28Z026.datum208.exponent
    Elkies28.K28Z026.datum206.root Elkies28.K28Z026.datum207.root Elkies28.K28Z026.datum208.root
    73623 73624 73625
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum206 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum206 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum206 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum207 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum207 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum207 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum208 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum208 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum208 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73625, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145936) =
      [(73623, 2), (73624, 2), (73625, 2)])

/-- Fully split scalar CSR row 145937, above 933463. -/
theorem row_145937 : ordinaryPi (FullData.A.row (145937 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933463) := ⟨Elkies28.K28Z026.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145937 : Fin 149155) 933463
    Elkies28.K28Z026.datum212.translatedRoot Elkies28.K28Z026.datum213.translatedRoot Elkies28.K28Z026.datum214.translatedRoot
    Elkies28.K28Z026.datum212.exponent Elkies28.K28Z026.datum213.exponent Elkies28.K28Z026.datum214.exponent
    Elkies28.K28Z026.datum212.root Elkies28.K28Z026.datum213.root Elkies28.K28Z026.datum214.root
    73629 73630 73631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum212 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum212 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum212 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum213 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum213 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum213 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum214 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum214 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum214 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145937) =
      [(73629, 2), (73630, 2), (73631, 2)])

/-- Fully split scalar CSR row 145938, above 933601. -/
theorem row_145938 : ordinaryPi (FullData.A.row (145938 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933601) := ⟨Elkies28.K28Z026.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145938 : Fin 149155) 933601
    Elkies28.K28Z026.datum220.translatedRoot Elkies28.K28Z026.datum221.translatedRoot Elkies28.K28Z026.datum222.translatedRoot
    Elkies28.K28Z026.datum220.exponent Elkies28.K28Z026.datum221.exponent Elkies28.K28Z026.datum222.exponent
    Elkies28.K28Z026.datum220.root Elkies28.K28Z026.datum221.root Elkies28.K28Z026.datum222.root
    73637 73638 73639
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum220 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum220 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum220 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum221 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum221 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum221 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum222 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum222 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum222 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73639, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145938) =
      [(73637, 2), (73638, 2), (73639, 2)])

/-- Fully split scalar CSR row 145939, above 933607. -/
theorem row_145939 : ordinaryPi (FullData.A.row (145939 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933607) := ⟨Elkies28.K28Z026.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145939 : Fin 149155) 933607
    Elkies28.K28Z026.datum223.translatedRoot Elkies28.K28Z026.datum224.translatedRoot Elkies28.K28Z026.datum225.translatedRoot
    Elkies28.K28Z026.datum223.exponent Elkies28.K28Z026.datum224.exponent Elkies28.K28Z026.datum225.exponent
    Elkies28.K28Z026.datum223.root Elkies28.K28Z026.datum224.root Elkies28.K28Z026.datum225.root
    73640 73641 73642
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum223 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum223 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum223 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum224 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum224 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum224 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum225 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum225 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum225 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73642, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145939) =
      [(73640, 2), (73641, 2), (73642, 2)])

/-- Fully split scalar CSR row 145940, above 933677. -/
theorem row_145940 : ordinaryPi (FullData.A.row (145940 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933677) := ⟨Elkies28.K28Z026.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145940 : Fin 149155) 933677
    Elkies28.K28Z026.datum229.translatedRoot Elkies28.K28Z026.datum230.translatedRoot Elkies28.K28Z026.datum231.translatedRoot
    Elkies28.K28Z026.datum229.exponent Elkies28.K28Z026.datum230.exponent Elkies28.K28Z026.datum231.exponent
    Elkies28.K28Z026.datum229.root Elkies28.K28Z026.datum230.root Elkies28.K28Z026.datum231.root
    73646 73647 73648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum229 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum229 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum229 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum230 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum230 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum230 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum231 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum231 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum231 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145940) =
      [(73646, 2), (73647, 2), (73648, 2)])

/-- Fully split scalar CSR row 145941, above 933703. -/
theorem row_145941 : ordinaryPi (FullData.A.row (145941 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933703) := ⟨Elkies28.K28Z026.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145941 : Fin 149155) 933703
    Elkies28.K28Z026.datum232.translatedRoot Elkies28.K28Z026.datum233.translatedRoot Elkies28.K28Z026.datum234.translatedRoot
    Elkies28.K28Z026.datum232.exponent Elkies28.K28Z026.datum233.exponent Elkies28.K28Z026.datum234.exponent
    Elkies28.K28Z026.datum232.root Elkies28.K28Z026.datum233.root Elkies28.K28Z026.datum234.root
    73649 73650 73651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum232 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum232 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum232 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum233 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum233 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum233 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum234 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum234 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum234 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145941) =
      [(73649, 2), (73650, 2), (73651, 2)])

/-- Fully split scalar CSR row 145942, above 933787. -/
theorem row_145942 : ordinaryPi (FullData.A.row (145942 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933787) := ⟨Elkies28.K28Z026.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145942 : Fin 149155) 933787
    Elkies28.K28Z026.datum236.translatedRoot Elkies28.K28Z026.datum237.translatedRoot Elkies28.K28Z026.datum238.translatedRoot
    Elkies28.K28Z026.datum236.exponent Elkies28.K28Z026.datum237.exponent Elkies28.K28Z026.datum238.exponent
    Elkies28.K28Z026.datum236.root Elkies28.K28Z026.datum237.root Elkies28.K28Z026.datum238.root
    73653 73654 73655
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum236 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum236 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum236 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum237 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum237 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum237 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum238 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum238 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum238 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73655, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145942) =
      [(73653, 2), (73654, 2), (73655, 2)])

/-- Fully split scalar CSR row 145943, above 933923. -/
theorem row_145943 : ordinaryPi (FullData.A.row (145943 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933923) := ⟨Elkies28.K28Z026.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145943 : Fin 149155) 933923
    Elkies28.K28Z026.datum247.translatedRoot Elkies28.K28Z026.datum248.translatedRoot Elkies28.K28Z026.datum249.translatedRoot
    Elkies28.K28Z026.datum247.exponent Elkies28.K28Z026.datum248.exponent Elkies28.K28Z026.datum249.exponent
    Elkies28.K28Z026.datum247.root Elkies28.K28Z026.datum248.root Elkies28.K28Z026.datum249.root
    73664 73665 73666
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum247 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum247 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum247 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum248 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum248 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum248 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum249 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum249 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum249 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73666, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145943) =
      [(73664, 2), (73665, 2), (73666, 2)])

/-- Fully split scalar CSR row 145944, above 933931. -/
theorem row_145944 : ordinaryPi (FullData.A.row (145944 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 933931) := ⟨Elkies28.K28Z026.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145944 : Fin 149155) 933931
    Elkies28.K28Z026.datum250.translatedRoot Elkies28.K28Z026.datum251.translatedRoot Elkies28.K28Z026.datum252.translatedRoot
    Elkies28.K28Z026.datum250.exponent Elkies28.K28Z026.datum251.exponent Elkies28.K28Z026.datum252.exponent
    Elkies28.K28Z026.datum250.root Elkies28.K28Z026.datum251.root Elkies28.K28Z026.datum252.root
    73667 73668 73669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum250 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum250 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum250 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum251 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum251 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum251 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum252 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum252 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum252 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145944) =
      [(73667, 2), (73668, 2), (73669, 2)])

/-- Fully split scalar CSR row 145945, above 934127. -/
theorem row_145945 : ordinaryPi (FullData.A.row (145945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 934127) := ⟨Elkies28.K28Z026.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145945 : Fin 149155) 934127
    Elkies28.K28Z026.datum267.translatedRoot Elkies28.K28Z026.datum268.translatedRoot Elkies28.K28Z026.datum269.translatedRoot
    Elkies28.K28Z026.datum267.exponent Elkies28.K28Z026.datum268.exponent Elkies28.K28Z026.datum269.exponent
    Elkies28.K28Z026.datum267.root Elkies28.K28Z026.datum268.root Elkies28.K28Z026.datum269.root
    73684 73685 73686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum267 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum267 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum267 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum268 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum268 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum268 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum269 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum269 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum269 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145945) =
      [(73684, 2), (73685, 2), (73686, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
