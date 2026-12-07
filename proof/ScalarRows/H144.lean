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
/-- Fully split scalar CSR row 148046, above 1107203. -/
theorem row_148046 : ordinaryPi (FullData.A.row (148046 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1107203) := ⟨Elkies28.K28Z038.datum778.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148046 : Fin 149155) 1107203
    Elkies28.K28Z038.datum778.translatedRoot Elkies28.K28Z038.datum779.translatedRoot Elkies28.K28Z038.datum780.translatedRoot
    Elkies28.K28Z038.datum778.exponent Elkies28.K28Z038.datum779.exponent Elkies28.K28Z038.datum780.exponent
    Elkies28.K28Z038.datum778.root Elkies28.K28Z038.datum779.root Elkies28.K28Z038.datum780.root
    86195 86196 86197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum778 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum778 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum778 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum779 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum779 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum779 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum780 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum780 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum780 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148046) =
      [(86195, 2), (86196, 2), (86197, 2)])

/-- Fully split scalar CSR row 148047, above 1107269. -/
theorem row_148047 : ordinaryPi (FullData.A.row (148047 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1107269) := ⟨Elkies28.K28Z038.datum782.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148047 : Fin 149155) 1107269
    Elkies28.K28Z038.datum782.translatedRoot Elkies28.K28Z038.datum783.translatedRoot Elkies28.K28Z038.datum784.translatedRoot
    Elkies28.K28Z038.datum782.exponent Elkies28.K28Z038.datum783.exponent Elkies28.K28Z038.datum784.exponent
    Elkies28.K28Z038.datum782.root Elkies28.K28Z038.datum783.root Elkies28.K28Z038.datum784.root
    86199 86200 86201
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum782 ∈ Elkies28.K28C430.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum782 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum782 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum783 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum783 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum783 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum784 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum784 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum784 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86201, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148047) =
      [(86199, 2), (86200, 2), (86201, 2)])

/-- Fully split scalar CSR row 148048, above 1107319. -/
theorem row_148048 : ordinaryPi (FullData.A.row (148048 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1107319) := ⟨Elkies28.K28Z038.datum785.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148048 : Fin 149155) 1107319
    Elkies28.K28Z038.datum785.translatedRoot Elkies28.K28Z038.datum786.translatedRoot Elkies28.K28Z038.datum787.translatedRoot
    Elkies28.K28Z038.datum785.exponent Elkies28.K28Z038.datum786.exponent Elkies28.K28Z038.datum787.exponent
    Elkies28.K28Z038.datum785.root Elkies28.K28Z038.datum786.root Elkies28.K28Z038.datum787.root
    86202 86203 86204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum785 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum785 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum785 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum786 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum786 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum786 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum787 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum787 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum787 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148048) =
      [(86202, 2), (86203, 2), (86204, 2)])

/-- Fully split scalar CSR row 148049, above 1107439. -/
theorem row_148049 : ordinaryPi (FullData.A.row (148049 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1107439) := ⟨Elkies28.K28Z038.datum794.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148049 : Fin 149155) 1107439
    Elkies28.K28Z038.datum794.translatedRoot Elkies28.K28Z038.datum795.translatedRoot Elkies28.K28Z038.datum796.translatedRoot
    Elkies28.K28Z038.datum794.exponent Elkies28.K28Z038.datum795.exponent Elkies28.K28Z038.datum796.exponent
    Elkies28.K28Z038.datum794.root Elkies28.K28Z038.datum795.root Elkies28.K28Z038.datum796.root
    86211 86212 86213
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum794 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum794 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum794 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum795 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum795 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum795 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum796 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum796 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum796 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86213, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148049) =
      [(86211, 2), (86212, 2), (86213, 2)])

/-- Fully split scalar CSR row 148050, above 1107583. -/
theorem row_148050 : ordinaryPi (FullData.A.row (148050 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1107583) := ⟨Elkies28.K28Z038.datum802.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148050 : Fin 149155) 1107583
    Elkies28.K28Z038.datum802.translatedRoot Elkies28.K28Z038.datum803.translatedRoot Elkies28.K28Z038.datum804.translatedRoot
    Elkies28.K28Z038.datum802.exponent Elkies28.K28Z038.datum803.exponent Elkies28.K28Z038.datum804.exponent
    Elkies28.K28Z038.datum802.root Elkies28.K28Z038.datum803.root Elkies28.K28Z038.datum804.root
    86219 86220 86221
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum802 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum802 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum802 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum803 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum803 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum803 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum804 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum804 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum804 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86221, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148050) =
      [(86219, 2), (86220, 2), (86221, 2)])

/-- Fully split scalar CSR row 148051, above 1107677. -/
theorem row_148051 : ordinaryPi (FullData.A.row (148051 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1107677) := ⟨Elkies28.K28Z038.datum807.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148051 : Fin 149155) 1107677
    Elkies28.K28Z038.datum807.translatedRoot Elkies28.K28Z038.datum808.translatedRoot Elkies28.K28Z038.datum809.translatedRoot
    Elkies28.K28Z038.datum807.exponent Elkies28.K28Z038.datum808.exponent Elkies28.K28Z038.datum809.exponent
    Elkies28.K28Z038.datum807.root Elkies28.K28Z038.datum808.root Elkies28.K28Z038.datum809.root
    86224 86225 86226
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum807 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum807 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum807 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum808 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum808 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum808 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum809 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum809 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum809 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86226, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148051) =
      [(86224, 2), (86225, 2), (86226, 2)])

/-- Fully split scalar CSR row 148052, above 1107881. -/
theorem row_148052 : ordinaryPi (FullData.A.row (148052 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1107881) := ⟨Elkies28.K28Z038.datum821.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148052 : Fin 149155) 1107881
    Elkies28.K28Z038.datum821.translatedRoot Elkies28.K28Z038.datum822.translatedRoot Elkies28.K28Z038.datum823.translatedRoot
    Elkies28.K28Z038.datum821.exponent Elkies28.K28Z038.datum822.exponent Elkies28.K28Z038.datum823.exponent
    Elkies28.K28Z038.datum821.root Elkies28.K28Z038.datum822.root Elkies28.K28Z038.datum823.root
    86238 86239 86240
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum821 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum821 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum821 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum822 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum822 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum822 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum823 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum823 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum823 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86240, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148052) =
      [(86238, 2), (86239, 2), (86240, 2)])

/-- Fully split scalar CSR row 148053, above 1107913. -/
theorem row_148053 : ordinaryPi (FullData.A.row (148053 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1107913) := ⟨Elkies28.K28Z038.datum825.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148053 : Fin 149155) 1107913
    Elkies28.K28Z038.datum825.translatedRoot Elkies28.K28Z038.datum826.translatedRoot Elkies28.K28Z038.datum827.translatedRoot
    Elkies28.K28Z038.datum825.exponent Elkies28.K28Z038.datum826.exponent Elkies28.K28Z038.datum827.exponent
    Elkies28.K28Z038.datum825.root Elkies28.K28Z038.datum826.root Elkies28.K28Z038.datum827.root
    86242 86243 86244
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum825 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum825 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum825 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum826 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum826 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum826 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum827 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum827 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum827 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86244, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148053) =
      [(86242, 2), (86243, 2), (86244, 2)])

/-- Fully split scalar CSR row 148054, above 1107917. -/
theorem row_148054 : ordinaryPi (FullData.A.row (148054 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1107917) := ⟨Elkies28.K28Z038.datum828.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148054 : Fin 149155) 1107917
    Elkies28.K28Z038.datum828.translatedRoot Elkies28.K28Z038.datum829.translatedRoot Elkies28.K28Z038.datum830.translatedRoot
    Elkies28.K28Z038.datum828.exponent Elkies28.K28Z038.datum829.exponent Elkies28.K28Z038.datum830.exponent
    Elkies28.K28Z038.datum828.root Elkies28.K28Z038.datum829.root Elkies28.K28Z038.datum830.root
    86245 86246 86247
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum828 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum828 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum828 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum829 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum829 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum829 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum830 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum830 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum830 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86247, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148054) =
      [(86245, 2), (86246, 2), (86247, 2)])

/-- Fully split scalar CSR row 148055, above 1108007. -/
theorem row_148055 : ordinaryPi (FullData.A.row (148055 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1108007) := ⟨Elkies28.K28Z038.datum835.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148055 : Fin 149155) 1108007
    Elkies28.K28Z038.datum835.translatedRoot Elkies28.K28Z038.datum836.translatedRoot Elkies28.K28Z038.datum837.translatedRoot
    Elkies28.K28Z038.datum835.exponent Elkies28.K28Z038.datum836.exponent Elkies28.K28Z038.datum837.exponent
    Elkies28.K28Z038.datum835.root Elkies28.K28Z038.datum836.root Elkies28.K28Z038.datum837.root
    86252 86253 86254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum835 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum835 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum835 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum836 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum836 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum836 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum837 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum837 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum837 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148055) =
      [(86252, 2), (86253, 2), (86254, 2)])

/-- Fully split scalar CSR row 148056, above 1108171. -/
theorem row_148056 : ordinaryPi (FullData.A.row (148056 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1108171) := ⟨Elkies28.K28Z038.datum845.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148056 : Fin 149155) 1108171
    Elkies28.K28Z038.datum845.translatedRoot Elkies28.K28Z038.datum846.translatedRoot Elkies28.K28Z038.datum847.translatedRoot
    Elkies28.K28Z038.datum845.exponent Elkies28.K28Z038.datum846.exponent Elkies28.K28Z038.datum847.exponent
    Elkies28.K28Z038.datum845.root Elkies28.K28Z038.datum846.root Elkies28.K28Z038.datum847.root
    86262 86263 86264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum845 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum845 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum845 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum846 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum846 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum846 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum847 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum847 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum847 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148056) =
      [(86262, 2), (86263, 2), (86264, 2)])

/-- Fully split scalar CSR row 148057, above 1108241. -/
theorem row_148057 : ordinaryPi (FullData.A.row (148057 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1108241) := ⟨Elkies28.K28Z038.datum850.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148057 : Fin 149155) 1108241
    Elkies28.K28Z038.datum850.translatedRoot Elkies28.K28Z038.datum851.translatedRoot Elkies28.K28Z038.datum852.translatedRoot
    Elkies28.K28Z038.datum850.exponent Elkies28.K28Z038.datum851.exponent Elkies28.K28Z038.datum852.exponent
    Elkies28.K28Z038.datum850.root Elkies28.K28Z038.datum851.root Elkies28.K28Z038.datum852.root
    86267 86268 86269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum850 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum850 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum850 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum851 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum851 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum851 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum852 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum852 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum852 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148057) =
      [(86267, 2), (86268, 2), (86269, 2)])

/-- Fully split scalar CSR row 148058, above 1108321. -/
theorem row_148058 : ordinaryPi (FullData.A.row (148058 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1108321) := ⟨Elkies28.K28Z038.datum856.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148058 : Fin 149155) 1108321
    Elkies28.K28Z038.datum856.translatedRoot Elkies28.K28Z038.datum857.translatedRoot Elkies28.K28Z038.datum858.translatedRoot
    Elkies28.K28Z038.datum856.exponent Elkies28.K28Z038.datum857.exponent Elkies28.K28Z038.datum858.exponent
    Elkies28.K28Z038.datum856.root Elkies28.K28Z038.datum857.root Elkies28.K28Z038.datum858.root
    86273 86274 86275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum856 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum856 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum856 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum857 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum857 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum857 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum858 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum858 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum858 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148058) =
      [(86273, 2), (86274, 2), (86275, 2)])

/-- Fully split scalar CSR row 148059, above 1108469. -/
theorem row_148059 : ordinaryPi (FullData.A.row (148059 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1108469) := ⟨Elkies28.K28Z038.datum867.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148059 : Fin 149155) 1108469
    Elkies28.K28Z038.datum867.translatedRoot Elkies28.K28Z038.datum868.translatedRoot Elkies28.K28Z038.datum869.translatedRoot
    Elkies28.K28Z038.datum867.exponent Elkies28.K28Z038.datum868.exponent Elkies28.K28Z038.datum869.exponent
    Elkies28.K28Z038.datum867.root Elkies28.K28Z038.datum868.root Elkies28.K28Z038.datum869.root
    86284 86285 86286
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum867 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum867 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum867 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum868 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum868 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum868 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum869 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum869 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum869 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86286, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148059) =
      [(86284, 2), (86285, 2), (86286, 2)])

/-- Fully split scalar CSR row 148060, above 1108489. -/
theorem row_148060 : ordinaryPi (FullData.A.row (148060 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1108489) := ⟨Elkies28.K28Z038.datum872.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148060 : Fin 149155) 1108489
    Elkies28.K28Z038.datum872.translatedRoot Elkies28.K28Z038.datum873.translatedRoot Elkies28.K28Z038.datum874.translatedRoot
    Elkies28.K28Z038.datum872.exponent Elkies28.K28Z038.datum873.exponent Elkies28.K28Z038.datum874.exponent
    Elkies28.K28Z038.datum872.root Elkies28.K28Z038.datum873.root Elkies28.K28Z038.datum874.root
    86289 86290 86291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum872 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum872 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum872 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum873 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum873 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum873 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum874 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum874 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum874 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148060) =
      [(86289, 2), (86290, 2), (86291, 2)])

/-- Fully split scalar CSR row 148061, above 1108579. -/
theorem row_148061 : ordinaryPi (FullData.A.row (148061 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1108579) := ⟨Elkies28.K28Z038.datum879.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148061 : Fin 149155) 1108579
    Elkies28.K28Z038.datum879.translatedRoot Elkies28.K28Z038.datum880.translatedRoot Elkies28.K28Z038.datum881.translatedRoot
    Elkies28.K28Z038.datum879.exponent Elkies28.K28Z038.datum880.exponent Elkies28.K28Z038.datum881.exponent
    Elkies28.K28Z038.datum879.root Elkies28.K28Z038.datum880.root Elkies28.K28Z038.datum881.root
    86296 86297 86298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum879 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum879 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum879 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum880 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum880 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum880 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum881 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum881 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum881 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148061) =
      [(86296, 2), (86297, 2), (86298, 2)])

/-- Fully split scalar CSR row 148062, above 1108609. -/
theorem row_148062 : ordinaryPi (FullData.A.row (148062 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1108609) := ⟨Elkies28.K28Z038.datum883.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148062 : Fin 149155) 1108609
    Elkies28.K28Z038.datum883.translatedRoot Elkies28.K28Z038.datum884.translatedRoot Elkies28.K28Z038.datum885.translatedRoot
    Elkies28.K28Z038.datum883.exponent Elkies28.K28Z038.datum884.exponent Elkies28.K28Z038.datum885.exponent
    Elkies28.K28Z038.datum883.root Elkies28.K28Z038.datum884.root Elkies28.K28Z038.datum885.root
    86300 86301 86302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum883 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum883 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum883 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum884 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum884 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum884 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum885 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum885 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum885 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148062) =
      [(86300, 2), (86301, 2), (86302, 2)])

/-- Fully split scalar CSR row 148063, above 1108619. -/
theorem row_148063 : ordinaryPi (FullData.A.row (148063 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1108619) := ⟨Elkies28.K28Z038.datum886.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148063 : Fin 149155) 1108619
    Elkies28.K28Z038.datum886.translatedRoot Elkies28.K28Z038.datum887.translatedRoot Elkies28.K28Z038.datum888.translatedRoot
    Elkies28.K28Z038.datum886.exponent Elkies28.K28Z038.datum887.exponent Elkies28.K28Z038.datum888.exponent
    Elkies28.K28Z038.datum886.root Elkies28.K28Z038.datum887.root Elkies28.K28Z038.datum888.root
    86303 86304 86305
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum886 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum886 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum886 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum887 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum887 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum887 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum888 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum888 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum888 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86305, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148063) =
      [(86303, 2), (86304, 2), (86305, 2)])

/-- Fully split scalar CSR row 148064, above 1108717. -/
theorem row_148064 : ordinaryPi (FullData.A.row (148064 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1108717) := ⟨Elkies28.K28Z038.datum891.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148064 : Fin 149155) 1108717
    Elkies28.K28Z038.datum891.translatedRoot Elkies28.K28Z038.datum892.translatedRoot Elkies28.K28Z038.datum893.translatedRoot
    Elkies28.K28Z038.datum891.exponent Elkies28.K28Z038.datum892.exponent Elkies28.K28Z038.datum893.exponent
    Elkies28.K28Z038.datum891.root Elkies28.K28Z038.datum892.root Elkies28.K28Z038.datum893.root
    86308 86309 86310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum891 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum891 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum891 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum892 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum892 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum892 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum893 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum893 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum893 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148064) =
      [(86308, 2), (86309, 2), (86310, 2)])

/-- Fully split scalar CSR row 148065, above 1108903. -/
theorem row_148065 : ordinaryPi (FullData.A.row (148065 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1108903) := ⟨Elkies28.K28Z038.datum903.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148065 : Fin 149155) 1108903
    Elkies28.K28Z038.datum903.translatedRoot Elkies28.K28Z038.datum904.translatedRoot Elkies28.K28Z038.datum905.translatedRoot
    Elkies28.K28Z038.datum903.exponent Elkies28.K28Z038.datum904.exponent Elkies28.K28Z038.datum905.exponent
    Elkies28.K28Z038.datum903.root Elkies28.K28Z038.datum904.root Elkies28.K28Z038.datum905.root
    86320 86321 86322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum903 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum903 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum903 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum904 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum904 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum904 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum905 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum905 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum905 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148065) =
      [(86320, 2), (86321, 2), (86322, 2)])

/-- Fully split scalar CSR row 148066, above 1108909. -/
theorem row_148066 : ordinaryPi (FullData.A.row (148066 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1108909) := ⟨Elkies28.K28Z038.datum906.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148066 : Fin 149155) 1108909
    Elkies28.K28Z038.datum906.translatedRoot Elkies28.K28Z038.datum907.translatedRoot Elkies28.K28Z038.datum908.translatedRoot
    Elkies28.K28Z038.datum906.exponent Elkies28.K28Z038.datum907.exponent Elkies28.K28Z038.datum908.exponent
    Elkies28.K28Z038.datum906.root Elkies28.K28Z038.datum907.root Elkies28.K28Z038.datum908.root
    86323 86324 86325
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum906 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum906 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum906 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum907 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum907 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum907 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum908 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum908 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum908 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86325, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148066) =
      [(86323, 2), (86324, 2), (86325, 2)])

/-- Fully split scalar CSR row 148067, above 1109281. -/
theorem row_148067 : ordinaryPi (FullData.A.row (148067 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1109281) := ⟨Elkies28.K28Z038.datum924.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148067 : Fin 149155) 1109281
    Elkies28.K28Z038.datum924.translatedRoot Elkies28.K28Z038.datum925.translatedRoot Elkies28.K28Z038.datum926.translatedRoot
    Elkies28.K28Z038.datum924.exponent Elkies28.K28Z038.datum925.exponent Elkies28.K28Z038.datum926.exponent
    Elkies28.K28Z038.datum924.root Elkies28.K28Z038.datum925.root Elkies28.K28Z038.datum926.root
    86341 86342 86343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum924 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum924 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum924 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum925 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum925 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum925 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum926 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum926 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum926 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148067) =
      [(86341, 2), (86342, 2), (86343, 2)])

/-- Fully split scalar CSR row 148068, above 1109363. -/
theorem row_148068 : ordinaryPi (FullData.A.row (148068 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1109363) := ⟨Elkies28.K28Z038.datum930.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148068 : Fin 149155) 1109363
    Elkies28.K28Z038.datum930.translatedRoot Elkies28.K28Z038.datum931.translatedRoot Elkies28.K28Z038.datum932.translatedRoot
    Elkies28.K28Z038.datum930.exponent Elkies28.K28Z038.datum931.exponent Elkies28.K28Z038.datum932.exponent
    Elkies28.K28Z038.datum930.root Elkies28.K28Z038.datum931.root Elkies28.K28Z038.datum932.root
    86347 86348 86349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum930 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum930 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum930 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum931 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum931 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum931 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum932 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum932 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum932 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148068) =
      [(86347, 2), (86348, 2), (86349, 2)])

/-- Fully split scalar CSR row 148069, above 1109431. -/
theorem row_148069 : ordinaryPi (FullData.A.row (148069 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1109431) := ⟨Elkies28.K28Z038.datum937.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148069 : Fin 149155) 1109431
    Elkies28.K28Z038.datum937.translatedRoot Elkies28.K28Z038.datum938.translatedRoot Elkies28.K28Z038.datum939.translatedRoot
    Elkies28.K28Z038.datum937.exponent Elkies28.K28Z038.datum938.exponent Elkies28.K28Z038.datum939.exponent
    Elkies28.K28Z038.datum937.root Elkies28.K28Z038.datum938.root Elkies28.K28Z038.datum939.root
    86354 86355 86356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum937 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum937 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum937 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum938 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum938 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum938 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum939 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum939 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum939 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148069) =
      [(86354, 2), (86355, 2), (86356, 2)])

/-- Fully split scalar CSR row 148070, above 1109477. -/
theorem row_148070 : ordinaryPi (FullData.A.row (148070 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1109477) := ⟨Elkies28.K28Z038.datum941.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148070 : Fin 149155) 1109477
    Elkies28.K28Z038.datum941.translatedRoot Elkies28.K28Z038.datum942.translatedRoot Elkies28.K28Z038.datum943.translatedRoot
    Elkies28.K28Z038.datum941.exponent Elkies28.K28Z038.datum942.exponent Elkies28.K28Z038.datum943.exponent
    Elkies28.K28Z038.datum941.root Elkies28.K28Z038.datum942.root Elkies28.K28Z038.datum943.root
    86358 86359 86360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum941 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum941 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum941 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum942 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum942 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum942 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum943 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum943 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum943 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148070) =
      [(86358, 2), (86359, 2), (86360, 2)])

/-- Fully split scalar CSR row 148071, above 1109723. -/
theorem row_148071 : ordinaryPi (FullData.A.row (148071 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1109723) := ⟨Elkies28.K28Z038.datum953.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148071 : Fin 149155) 1109723
    Elkies28.K28Z038.datum953.translatedRoot Elkies28.K28Z038.datum954.translatedRoot Elkies28.K28Z038.datum955.translatedRoot
    Elkies28.K28Z038.datum953.exponent Elkies28.K28Z038.datum954.exponent Elkies28.K28Z038.datum955.exponent
    Elkies28.K28Z038.datum953.root Elkies28.K28Z038.datum954.root Elkies28.K28Z038.datum955.root
    86370 86371 86372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum953 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum953 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum953 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum954 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum954 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum954 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum955 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum955 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum955 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148071) =
      [(86370, 2), (86371, 2), (86372, 2)])

/-- Fully split scalar CSR row 148072, above 1110041. -/
theorem row_148072 : ordinaryPi (FullData.A.row (148072 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110041) := ⟨Elkies28.K28Z038.datum969.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148072 : Fin 149155) 1110041
    Elkies28.K28Z038.datum969.translatedRoot Elkies28.K28Z038.datum970.translatedRoot Elkies28.K28Z038.datum971.translatedRoot
    Elkies28.K28Z038.datum969.exponent Elkies28.K28Z038.datum970.exponent Elkies28.K28Z038.datum971.exponent
    Elkies28.K28Z038.datum969.root Elkies28.K28Z038.datum970.root Elkies28.K28Z038.datum971.root
    86386 86387 86388
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum969 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum969 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum969 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum970 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum970 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum970 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum971 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum971 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum971 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86388, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148072) =
      [(86386, 2), (86387, 2), (86388, 2)])

/-- Fully split scalar CSR row 148073, above 1110223. -/
theorem row_148073 : ordinaryPi (FullData.A.row (148073 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110223) := ⟨Elkies28.K28Z038.datum977.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148073 : Fin 149155) 1110223
    Elkies28.K28Z038.datum977.translatedRoot Elkies28.K28Z038.datum978.translatedRoot Elkies28.K28Z038.datum979.translatedRoot
    Elkies28.K28Z038.datum977.exponent Elkies28.K28Z038.datum978.exponent Elkies28.K28Z038.datum979.exponent
    Elkies28.K28Z038.datum977.root Elkies28.K28Z038.datum978.root Elkies28.K28Z038.datum979.root
    86394 86395 86396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum977 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum977 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum977 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum978 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum978 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum978 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum979 ∈ Elkies28.K28C431.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum979 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum979 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148073) =
      [(86394, 2), (86395, 2), (86396, 2)])

/-- Fully split scalar CSR row 148074, above 1110313. -/
theorem row_148074 : ordinaryPi (FullData.A.row (148074 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110313) := ⟨Elkies28.K28Z038.datum983.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148074 : Fin 149155) 1110313
    Elkies28.K28Z038.datum983.translatedRoot Elkies28.K28Z038.datum984.translatedRoot Elkies28.K28Z038.datum985.translatedRoot
    Elkies28.K28Z038.datum983.exponent Elkies28.K28Z038.datum984.exponent Elkies28.K28Z038.datum985.exponent
    Elkies28.K28Z038.datum983.root Elkies28.K28Z038.datum984.root Elkies28.K28Z038.datum985.root
    86400 86401 86402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum983 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum983 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum983 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum984 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum984 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum984 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum985 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum985 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum985 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148074) =
      [(86400, 2), (86401, 2), (86402, 2)])

/-- Fully split scalar CSR row 148075, above 1110349. -/
theorem row_148075 : ordinaryPi (FullData.A.row (148075 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110349) := ⟨Elkies28.K28Z038.datum987.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148075 : Fin 149155) 1110349
    Elkies28.K28Z038.datum987.translatedRoot Elkies28.K28Z038.datum988.translatedRoot Elkies28.K28Z038.datum989.translatedRoot
    Elkies28.K28Z038.datum987.exponent Elkies28.K28Z038.datum988.exponent Elkies28.K28Z038.datum989.exponent
    Elkies28.K28Z038.datum987.root Elkies28.K28Z038.datum988.root Elkies28.K28Z038.datum989.root
    86404 86405 86406
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum987 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum987 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum987 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum988 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum988 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum988 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum989 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum989 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum989 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86406, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148075) =
      [(86404, 2), (86405, 2), (86406, 2)])

/-- Fully split scalar CSR row 148076, above 1110517. -/
theorem row_148076 : ordinaryPi (FullData.A.row (148076 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110517) := ⟨Elkies28.K28Z038.datum997.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148076 : Fin 149155) 1110517
    Elkies28.K28Z038.datum997.translatedRoot Elkies28.K28Z038.datum998.translatedRoot Elkies28.K28Z038.datum999.translatedRoot
    Elkies28.K28Z038.datum997.exponent Elkies28.K28Z038.datum998.exponent Elkies28.K28Z038.datum999.exponent
    Elkies28.K28Z038.datum997.root Elkies28.K28Z038.datum998.root Elkies28.K28Z038.datum999.root
    86414 86415 86416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum997 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum997 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum997 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum998 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum998 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum998 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum999 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum999 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum999 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148076) =
      [(86414, 2), (86415, 2), (86416, 2)])

/-- Fully split scalar CSR row 148077, above 1110521. -/
theorem row_148077 : ordinaryPi (FullData.A.row (148077 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110521) := ⟨Elkies28.K28Z039.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148077 : Fin 149155) 1110521
    Elkies28.K28Z039.datum000.translatedRoot Elkies28.K28Z039.datum001.translatedRoot Elkies28.K28Z039.datum002.translatedRoot
    Elkies28.K28Z039.datum000.exponent Elkies28.K28Z039.datum001.exponent Elkies28.K28Z039.datum002.exponent
    Elkies28.K28Z039.datum000.root Elkies28.K28Z039.datum001.root Elkies28.K28Z039.datum002.root
    86417 86418 86419
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum000 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum000 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum000 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum001 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum001 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum001 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum002 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum002 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum002 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86419, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148077) =
      [(86417, 2), (86418, 2), (86419, 2)])

/-- Fully split scalar CSR row 148078, above 1110523. -/
theorem row_148078 : ordinaryPi (FullData.A.row (148078 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110523) := ⟨Elkies28.K28Z039.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148078 : Fin 149155) 1110523
    Elkies28.K28Z039.datum003.translatedRoot Elkies28.K28Z039.datum004.translatedRoot Elkies28.K28Z039.datum005.translatedRoot
    Elkies28.K28Z039.datum003.exponent Elkies28.K28Z039.datum004.exponent Elkies28.K28Z039.datum005.exponent
    Elkies28.K28Z039.datum003.root Elkies28.K28Z039.datum004.root Elkies28.K28Z039.datum005.root
    86420 86421 86422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum003 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum003 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum003 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum004 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum004 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum004 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum005 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum005 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum005 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148078) =
      [(86420, 2), (86421, 2), (86422, 2)])

/-- Fully split scalar CSR row 148079, above 1110533. -/
theorem row_148079 : ordinaryPi (FullData.A.row (148079 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110533) := ⟨Elkies28.K28Z039.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148079 : Fin 149155) 1110533
    Elkies28.K28Z039.datum006.translatedRoot Elkies28.K28Z039.datum007.translatedRoot Elkies28.K28Z039.datum008.translatedRoot
    Elkies28.K28Z039.datum006.exponent Elkies28.K28Z039.datum007.exponent Elkies28.K28Z039.datum008.exponent
    Elkies28.K28Z039.datum006.root Elkies28.K28Z039.datum007.root Elkies28.K28Z039.datum008.root
    86423 86424 86425
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum006 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum006 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum006 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum007 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum007 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum007 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum008 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum008 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum008 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86425, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148079) =
      [(86423, 2), (86424, 2), (86425, 2)])

/-- Fully split scalar CSR row 148080, above 1110541. -/
theorem row_148080 : ordinaryPi (FullData.A.row (148080 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110541) := ⟨Elkies28.K28Z039.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148080 : Fin 149155) 1110541
    Elkies28.K28Z039.datum009.translatedRoot Elkies28.K28Z039.datum010.translatedRoot Elkies28.K28Z039.datum011.translatedRoot
    Elkies28.K28Z039.datum009.exponent Elkies28.K28Z039.datum010.exponent Elkies28.K28Z039.datum011.exponent
    Elkies28.K28Z039.datum009.root Elkies28.K28Z039.datum010.root Elkies28.K28Z039.datum011.root
    86426 86427 86428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum009 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum009 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum009 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum010 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum010 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum010 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum011 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum011 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum011 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148080) =
      [(86426, 2), (86427, 2), (86428, 2)])

/-- Fully split scalar CSR row 148081, above 1110617. -/
theorem row_148081 : ordinaryPi (FullData.A.row (148081 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110617) := ⟨Elkies28.K28Z039.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148081 : Fin 149155) 1110617
    Elkies28.K28Z039.datum016.translatedRoot Elkies28.K28Z039.datum017.translatedRoot Elkies28.K28Z039.datum018.translatedRoot
    Elkies28.K28Z039.datum016.exponent Elkies28.K28Z039.datum017.exponent Elkies28.K28Z039.datum018.exponent
    Elkies28.K28Z039.datum016.root Elkies28.K28Z039.datum017.root Elkies28.K28Z039.datum018.root
    86433 86434 86435
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum016 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum016 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum016 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum017 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum017 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum017 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum018 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum018 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum018 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86435, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148081) =
      [(86433, 2), (86434, 2), (86435, 2)])

/-- Fully split scalar CSR row 148082, above 1110719. -/
theorem row_148082 : ordinaryPi (FullData.A.row (148082 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110719) := ⟨Elkies28.K28Z039.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148082 : Fin 149155) 1110719
    Elkies28.K28Z039.datum021.translatedRoot Elkies28.K28Z039.datum022.translatedRoot Elkies28.K28Z039.datum023.translatedRoot
    Elkies28.K28Z039.datum021.exponent Elkies28.K28Z039.datum022.exponent Elkies28.K28Z039.datum023.exponent
    Elkies28.K28Z039.datum021.root Elkies28.K28Z039.datum022.root Elkies28.K28Z039.datum023.root
    86438 86439 86440
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum021 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum021 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum021 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum022 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum022 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum022 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum023 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum023 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum023 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86440, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148082) =
      [(86438, 2), (86439, 2), (86440, 2)])

/-- Fully split scalar CSR row 148083, above 1110859. -/
theorem row_148083 : ordinaryPi (FullData.A.row (148083 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110859) := ⟨Elkies28.K28Z039.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148083 : Fin 149155) 1110859
    Elkies28.K28Z039.datum029.translatedRoot Elkies28.K28Z039.datum030.translatedRoot Elkies28.K28Z039.datum031.translatedRoot
    Elkies28.K28Z039.datum029.exponent Elkies28.K28Z039.datum030.exponent Elkies28.K28Z039.datum031.exponent
    Elkies28.K28Z039.datum029.root Elkies28.K28Z039.datum030.root Elkies28.K28Z039.datum031.root
    86446 86447 86448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum029 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum029 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum029 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum030 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum030 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum030 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum031 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum031 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum031 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148083) =
      [(86446, 2), (86447, 2), (86448, 2)])

/-- Fully split scalar CSR row 148084, above 1110943. -/
theorem row_148084 : ordinaryPi (FullData.A.row (148084 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110943) := ⟨Elkies28.K28Z039.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148084 : Fin 149155) 1110943
    Elkies28.K28Z039.datum035.translatedRoot Elkies28.K28Z039.datum036.translatedRoot Elkies28.K28Z039.datum037.translatedRoot
    Elkies28.K28Z039.datum035.exponent Elkies28.K28Z039.datum036.exponent Elkies28.K28Z039.datum037.exponent
    Elkies28.K28Z039.datum035.root Elkies28.K28Z039.datum036.root Elkies28.K28Z039.datum037.root
    86452 86453 86454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum035 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum035 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum035 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum036 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum036 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum036 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum037 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum037 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum037 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148084) =
      [(86452, 2), (86453, 2), (86454, 2)])

/-- Fully split scalar CSR row 148085, above 1110959. -/
theorem row_148085 : ordinaryPi (FullData.A.row (148085 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110959) := ⟨Elkies28.K28Z039.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148085 : Fin 149155) 1110959
    Elkies28.K28Z039.datum039.translatedRoot Elkies28.K28Z039.datum040.translatedRoot Elkies28.K28Z039.datum041.translatedRoot
    Elkies28.K28Z039.datum039.exponent Elkies28.K28Z039.datum040.exponent Elkies28.K28Z039.datum041.exponent
    Elkies28.K28Z039.datum039.root Elkies28.K28Z039.datum040.root Elkies28.K28Z039.datum041.root
    86456 86457 86458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum039 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum039 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum039 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum040 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum040 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum040 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum041 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum041 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum041 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148085) =
      [(86456, 2), (86457, 2), (86458, 2)])

/-- Fully split scalar CSR row 148086, above 1110973. -/
theorem row_148086 : ordinaryPi (FullData.A.row (148086 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1110973) := ⟨Elkies28.K28Z039.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148086 : Fin 149155) 1110973
    Elkies28.K28Z039.datum043.translatedRoot Elkies28.K28Z039.datum044.translatedRoot Elkies28.K28Z039.datum045.translatedRoot
    Elkies28.K28Z039.datum043.exponent Elkies28.K28Z039.datum044.exponent Elkies28.K28Z039.datum045.exponent
    Elkies28.K28Z039.datum043.root Elkies28.K28Z039.datum044.root Elkies28.K28Z039.datum045.root
    86460 86461 86462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum043 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum043 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum043 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum044 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum044 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum044 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum045 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum045 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum045 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148086) =
      [(86460, 2), (86461, 2), (86462, 2)])

/-- Fully split scalar CSR row 148087, above 1111049. -/
theorem row_148087 : ordinaryPi (FullData.A.row (148087 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111049) := ⟨Elkies28.K28Z039.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148087 : Fin 149155) 1111049
    Elkies28.K28Z039.datum050.translatedRoot Elkies28.K28Z039.datum051.translatedRoot Elkies28.K28Z039.datum052.translatedRoot
    Elkies28.K28Z039.datum050.exponent Elkies28.K28Z039.datum051.exponent Elkies28.K28Z039.datum052.exponent
    Elkies28.K28Z039.datum050.root Elkies28.K28Z039.datum051.root Elkies28.K28Z039.datum052.root
    86467 86468 86469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum050 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum050 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum050 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum051 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum051 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum051 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum052 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum052 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum052 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148087) =
      [(86467, 2), (86468, 2), (86469, 2)])

/-- Fully split scalar CSR row 148088, above 1111081. -/
theorem row_148088 : ordinaryPi (FullData.A.row (148088 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111081) := ⟨Elkies28.K28Z039.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148088 : Fin 149155) 1111081
    Elkies28.K28Z039.datum055.translatedRoot Elkies28.K28Z039.datum056.translatedRoot Elkies28.K28Z039.datum057.translatedRoot
    Elkies28.K28Z039.datum055.exponent Elkies28.K28Z039.datum056.exponent Elkies28.K28Z039.datum057.exponent
    Elkies28.K28Z039.datum055.root Elkies28.K28Z039.datum056.root Elkies28.K28Z039.datum057.root
    86472 86473 86474
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum055 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum055 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum055 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum056 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum056 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum056 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum057 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum057 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum057 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86474, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148088) =
      [(86472, 2), (86473, 2), (86474, 2)])

/-- Fully split scalar CSR row 148089, above 1111151. -/
theorem row_148089 : ordinaryPi (FullData.A.row (148089 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111151) := ⟨Elkies28.K28Z039.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148089 : Fin 149155) 1111151
    Elkies28.K28Z039.datum060.translatedRoot Elkies28.K28Z039.datum061.translatedRoot Elkies28.K28Z039.datum062.translatedRoot
    Elkies28.K28Z039.datum060.exponent Elkies28.K28Z039.datum061.exponent Elkies28.K28Z039.datum062.exponent
    Elkies28.K28Z039.datum060.root Elkies28.K28Z039.datum061.root Elkies28.K28Z039.datum062.root
    86477 86478 86479
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum060 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum060 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum060 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum061 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum061 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum061 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum062 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum062 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum062 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86479, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148089) =
      [(86477, 2), (86478, 2), (86479, 2)])

/-- Fully split scalar CSR row 148090, above 1111157. -/
theorem row_148090 : ordinaryPi (FullData.A.row (148090 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111157) := ⟨Elkies28.K28Z039.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148090 : Fin 149155) 1111157
    Elkies28.K28Z039.datum063.translatedRoot Elkies28.K28Z039.datum064.translatedRoot Elkies28.K28Z039.datum065.translatedRoot
    Elkies28.K28Z039.datum063.exponent Elkies28.K28Z039.datum064.exponent Elkies28.K28Z039.datum065.exponent
    Elkies28.K28Z039.datum063.root Elkies28.K28Z039.datum064.root Elkies28.K28Z039.datum065.root
    86480 86481 86482
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum063 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum063 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum063 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum064 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum064 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum064 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum065 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum065 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum065 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86482, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148090) =
      [(86480, 2), (86481, 2), (86482, 2)])

/-- Fully split scalar CSR row 148091, above 1111181. -/
theorem row_148091 : ordinaryPi (FullData.A.row (148091 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111181) := ⟨Elkies28.K28Z039.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148091 : Fin 149155) 1111181
    Elkies28.K28Z039.datum067.translatedRoot Elkies28.K28Z039.datum068.translatedRoot Elkies28.K28Z039.datum069.translatedRoot
    Elkies28.K28Z039.datum067.exponent Elkies28.K28Z039.datum068.exponent Elkies28.K28Z039.datum069.exponent
    Elkies28.K28Z039.datum067.root Elkies28.K28Z039.datum068.root Elkies28.K28Z039.datum069.root
    86484 86485 86486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum067 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum067 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum067 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum068 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum068 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum068 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum069 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum069 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum069 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148091) =
      [(86484, 2), (86485, 2), (86486, 2)])

/-- Fully split scalar CSR row 148092, above 1111219. -/
theorem row_148092 : ordinaryPi (FullData.A.row (148092 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111219) := ⟨Elkies28.K28Z039.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148092 : Fin 149155) 1111219
    Elkies28.K28Z039.datum071.translatedRoot Elkies28.K28Z039.datum072.translatedRoot Elkies28.K28Z039.datum073.translatedRoot
    Elkies28.K28Z039.datum071.exponent Elkies28.K28Z039.datum072.exponent Elkies28.K28Z039.datum073.exponent
    Elkies28.K28Z039.datum071.root Elkies28.K28Z039.datum072.root Elkies28.K28Z039.datum073.root
    86488 86489 86490
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum071 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum071 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum071 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum072 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum072 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum072 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum073 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum073 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum073 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86490, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148092) =
      [(86488, 2), (86489, 2), (86490, 2)])

/-- Fully split scalar CSR row 148093, above 1111361. -/
theorem row_148093 : ordinaryPi (FullData.A.row (148093 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111361) := ⟨Elkies28.K28Z039.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148093 : Fin 149155) 1111361
    Elkies28.K28Z039.datum078.translatedRoot Elkies28.K28Z039.datum079.translatedRoot Elkies28.K28Z039.datum080.translatedRoot
    Elkies28.K28Z039.datum078.exponent Elkies28.K28Z039.datum079.exponent Elkies28.K28Z039.datum080.exponent
    Elkies28.K28Z039.datum078.root Elkies28.K28Z039.datum079.root Elkies28.K28Z039.datum080.root
    86495 86496 86497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum078 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum078 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum078 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum079 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum079 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum079 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum080 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum080 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum080 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148093) =
      [(86495, 2), (86496, 2), (86497, 2)])

/-- Fully split scalar CSR row 148094, above 1111379. -/
theorem row_148094 : ordinaryPi (FullData.A.row (148094 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111379) := ⟨Elkies28.K28Z039.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148094 : Fin 149155) 1111379
    Elkies28.K28Z039.datum081.translatedRoot Elkies28.K28Z039.datum082.translatedRoot Elkies28.K28Z039.datum083.translatedRoot
    Elkies28.K28Z039.datum081.exponent Elkies28.K28Z039.datum082.exponent Elkies28.K28Z039.datum083.exponent
    Elkies28.K28Z039.datum081.root Elkies28.K28Z039.datum082.root Elkies28.K28Z039.datum083.root
    86498 86499 86500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum081 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum081 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum081 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum082 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum082 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum082 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum083 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum083 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum083 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148094) =
      [(86498, 2), (86499, 2), (86500, 2)])

/-- Fully split scalar CSR row 148095, above 1111423. -/
theorem row_148095 : ordinaryPi (FullData.A.row (148095 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111423) := ⟨Elkies28.K28Z039.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148095 : Fin 149155) 1111423
    Elkies28.K28Z039.datum086.translatedRoot Elkies28.K28Z039.datum087.translatedRoot Elkies28.K28Z039.datum088.translatedRoot
    Elkies28.K28Z039.datum086.exponent Elkies28.K28Z039.datum087.exponent Elkies28.K28Z039.datum088.exponent
    Elkies28.K28Z039.datum086.root Elkies28.K28Z039.datum087.root Elkies28.K28Z039.datum088.root
    86503 86504 86505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum086 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum086 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum086 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum087 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum087 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum087 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum088 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum088 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum088 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148095) =
      [(86503, 2), (86504, 2), (86505, 2)])

/-- Fully split scalar CSR row 148096, above 1111489. -/
theorem row_148096 : ordinaryPi (FullData.A.row (148096 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111489) := ⟨Elkies28.K28Z039.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148096 : Fin 149155) 1111489
    Elkies28.K28Z039.datum090.translatedRoot Elkies28.K28Z039.datum091.translatedRoot Elkies28.K28Z039.datum092.translatedRoot
    Elkies28.K28Z039.datum090.exponent Elkies28.K28Z039.datum091.exponent Elkies28.K28Z039.datum092.exponent
    Elkies28.K28Z039.datum090.root Elkies28.K28Z039.datum091.root Elkies28.K28Z039.datum092.root
    86507 86508 86509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum090 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum090 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum090 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum091 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum091 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum091 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum092 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum092 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum092 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148096) =
      [(86507, 2), (86508, 2), (86509, 2)])

/-- Fully split scalar CSR row 148097, above 1111531. -/
theorem row_148097 : ordinaryPi (FullData.A.row (148097 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111531) := ⟨Elkies28.K28Z039.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148097 : Fin 149155) 1111531
    Elkies28.K28Z039.datum093.translatedRoot Elkies28.K28Z039.datum094.translatedRoot Elkies28.K28Z039.datum095.translatedRoot
    Elkies28.K28Z039.datum093.exponent Elkies28.K28Z039.datum094.exponent Elkies28.K28Z039.datum095.exponent
    Elkies28.K28Z039.datum093.root Elkies28.K28Z039.datum094.root Elkies28.K28Z039.datum095.root
    86510 86511 86512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum093 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum093 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum093 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum094 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum094 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum094 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum095 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum095 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum095 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148097) =
      [(86510, 2), (86511, 2), (86512, 2)])

/-- Fully split scalar CSR row 148098, above 1111543. -/
theorem row_148098 : ordinaryPi (FullData.A.row (148098 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111543) := ⟨Elkies28.K28Z039.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148098 : Fin 149155) 1111543
    Elkies28.K28Z039.datum096.translatedRoot Elkies28.K28Z039.datum097.translatedRoot Elkies28.K28Z039.datum098.translatedRoot
    Elkies28.K28Z039.datum096.exponent Elkies28.K28Z039.datum097.exponent Elkies28.K28Z039.datum098.exponent
    Elkies28.K28Z039.datum096.root Elkies28.K28Z039.datum097.root Elkies28.K28Z039.datum098.root
    86513 86514 86515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum096 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum096 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum096 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum097 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum097 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum097 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum098 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum098 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum098 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148098) =
      [(86513, 2), (86514, 2), (86515, 2)])

/-- Fully split scalar CSR row 148099, above 1111559. -/
theorem row_148099 : ordinaryPi (FullData.A.row (148099 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111559) := ⟨Elkies28.K28Z039.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148099 : Fin 149155) 1111559
    Elkies28.K28Z039.datum100.translatedRoot Elkies28.K28Z039.datum101.translatedRoot Elkies28.K28Z039.datum102.translatedRoot
    Elkies28.K28Z039.datum100.exponent Elkies28.K28Z039.datum101.exponent Elkies28.K28Z039.datum102.exponent
    Elkies28.K28Z039.datum100.root Elkies28.K28Z039.datum101.root Elkies28.K28Z039.datum102.root
    86517 86518 86519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum100 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum100 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum100 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum101 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum101 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum101 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum102 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum102 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum102 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148099) =
      [(86517, 2), (86518, 2), (86519, 2)])

/-- Fully split scalar CSR row 148100, above 1111573. -/
theorem row_148100 : ordinaryPi (FullData.A.row (148100 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111573) := ⟨Elkies28.K28Z039.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148100 : Fin 149155) 1111573
    Elkies28.K28Z039.datum103.translatedRoot Elkies28.K28Z039.datum104.translatedRoot Elkies28.K28Z039.datum105.translatedRoot
    Elkies28.K28Z039.datum103.exponent Elkies28.K28Z039.datum104.exponent Elkies28.K28Z039.datum105.exponent
    Elkies28.K28Z039.datum103.root Elkies28.K28Z039.datum104.root Elkies28.K28Z039.datum105.root
    86520 86521 86522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum103 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum103 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum103 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum104 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum104 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum104 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum105 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum105 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum105 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148100) =
      [(86520, 2), (86521, 2), (86522, 2)])

/-- Fully split scalar CSR row 148101, above 1111577. -/
theorem row_148101 : ordinaryPi (FullData.A.row (148101 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111577) := ⟨Elkies28.K28Z039.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148101 : Fin 149155) 1111577
    Elkies28.K28Z039.datum106.translatedRoot Elkies28.K28Z039.datum107.translatedRoot Elkies28.K28Z039.datum108.translatedRoot
    Elkies28.K28Z039.datum106.exponent Elkies28.K28Z039.datum107.exponent Elkies28.K28Z039.datum108.exponent
    Elkies28.K28Z039.datum106.root Elkies28.K28Z039.datum107.root Elkies28.K28Z039.datum108.root
    86523 86524 86525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum106 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum106 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum106 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum107 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum107 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum107 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum108 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum108 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum108 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148101) =
      [(86523, 2), (86524, 2), (86525, 2)])

/-- Fully split scalar CSR row 148102, above 1111637. -/
theorem row_148102 : ordinaryPi (FullData.A.row (148102 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111637) := ⟨Elkies28.K28Z039.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148102 : Fin 149155) 1111637
    Elkies28.K28Z039.datum109.translatedRoot Elkies28.K28Z039.datum110.translatedRoot Elkies28.K28Z039.datum111.translatedRoot
    Elkies28.K28Z039.datum109.exponent Elkies28.K28Z039.datum110.exponent Elkies28.K28Z039.datum111.exponent
    Elkies28.K28Z039.datum109.root Elkies28.K28Z039.datum110.root Elkies28.K28Z039.datum111.root
    86526 86527 86528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum109 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum109 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum109 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum110 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum110 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum110 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum111 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum111 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum111 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148102) =
      [(86526, 2), (86527, 2), (86528, 2)])

/-- Fully split scalar CSR row 148103, above 1111673. -/
theorem row_148103 : ordinaryPi (FullData.A.row (148103 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111673) := ⟨Elkies28.K28Z039.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148103 : Fin 149155) 1111673
    Elkies28.K28Z039.datum115.translatedRoot Elkies28.K28Z039.datum116.translatedRoot Elkies28.K28Z039.datum117.translatedRoot
    Elkies28.K28Z039.datum115.exponent Elkies28.K28Z039.datum116.exponent Elkies28.K28Z039.datum117.exponent
    Elkies28.K28Z039.datum115.root Elkies28.K28Z039.datum116.root Elkies28.K28Z039.datum117.root
    86532 86533 86534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum115 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum115 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum115 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum116 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum116 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum116 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum117 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum117 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum117 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148103) =
      [(86532, 2), (86533, 2), (86534, 2)])

/-- Fully split scalar CSR row 148104, above 1111787. -/
theorem row_148104 : ordinaryPi (FullData.A.row (148104 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111787) := ⟨Elkies28.K28Z039.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148104 : Fin 149155) 1111787
    Elkies28.K28Z039.datum123.translatedRoot Elkies28.K28Z039.datum124.translatedRoot Elkies28.K28Z039.datum125.translatedRoot
    Elkies28.K28Z039.datum123.exponent Elkies28.K28Z039.datum124.exponent Elkies28.K28Z039.datum125.exponent
    Elkies28.K28Z039.datum123.root Elkies28.K28Z039.datum124.root Elkies28.K28Z039.datum125.root
    86540 86541 86542
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum123 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum123 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum123 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum124 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum124 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum124 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum125 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum125 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum125 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86542, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148104) =
      [(86540, 2), (86541, 2), (86542, 2)])

/-- Fully split scalar CSR row 148105, above 1111841. -/
theorem row_148105 : ordinaryPi (FullData.A.row (148105 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111841) := ⟨Elkies28.K28Z039.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148105 : Fin 149155) 1111841
    Elkies28.K28Z039.datum127.translatedRoot Elkies28.K28Z039.datum128.translatedRoot Elkies28.K28Z039.datum129.translatedRoot
    Elkies28.K28Z039.datum127.exponent Elkies28.K28Z039.datum128.exponent Elkies28.K28Z039.datum129.exponent
    Elkies28.K28Z039.datum127.root Elkies28.K28Z039.datum128.root Elkies28.K28Z039.datum129.root
    86544 86545 86546
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum127 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum127 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum127 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum128 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum128 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum128 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum129 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum129 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum129 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86546, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148105) =
      [(86544, 2), (86545, 2), (86546, 2)])

/-- Fully split scalar CSR row 148106, above 1111867. -/
theorem row_148106 : ordinaryPi (FullData.A.row (148106 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111867) := ⟨Elkies28.K28Z039.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148106 : Fin 149155) 1111867
    Elkies28.K28Z039.datum130.translatedRoot Elkies28.K28Z039.datum131.translatedRoot Elkies28.K28Z039.datum132.translatedRoot
    Elkies28.K28Z039.datum130.exponent Elkies28.K28Z039.datum131.exponent Elkies28.K28Z039.datum132.exponent
    Elkies28.K28Z039.datum130.root Elkies28.K28Z039.datum131.root Elkies28.K28Z039.datum132.root
    86547 86548 86549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum130 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum130 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum130 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum131 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum131 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum131 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum132 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum132 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum132 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148106) =
      [(86547, 2), (86548, 2), (86549, 2)])

/-- Fully split scalar CSR row 148107, above 1111933. -/
theorem row_148107 : ordinaryPi (FullData.A.row (148107 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1111933) := ⟨Elkies28.K28Z039.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148107 : Fin 149155) 1111933
    Elkies28.K28Z039.datum135.translatedRoot Elkies28.K28Z039.datum136.translatedRoot Elkies28.K28Z039.datum137.translatedRoot
    Elkies28.K28Z039.datum135.exponent Elkies28.K28Z039.datum136.exponent Elkies28.K28Z039.datum137.exponent
    Elkies28.K28Z039.datum135.root Elkies28.K28Z039.datum136.root Elkies28.K28Z039.datum137.root
    86552 86553 86554
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum135 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum135 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum135 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum136 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum136 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum136 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum137 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum137 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum137 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86554, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148107) =
      [(86552, 2), (86553, 2), (86554, 2)])

/-- Fully split scalar CSR row 148108, above 1112131. -/
theorem row_148108 : ordinaryPi (FullData.A.row (148108 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112131) := ⟨Elkies28.K28Z039.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148108 : Fin 149155) 1112131
    Elkies28.K28Z039.datum146.translatedRoot Elkies28.K28Z039.datum147.translatedRoot Elkies28.K28Z039.datum148.translatedRoot
    Elkies28.K28Z039.datum146.exponent Elkies28.K28Z039.datum147.exponent Elkies28.K28Z039.datum148.exponent
    Elkies28.K28Z039.datum146.root Elkies28.K28Z039.datum147.root Elkies28.K28Z039.datum148.root
    86563 86564 86565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum146 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum146 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum146 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum147 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum147 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum147 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum148 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum148 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum148 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148108) =
      [(86563, 2), (86564, 2), (86565, 2)])

/-- Fully split scalar CSR row 148109, above 1112141. -/
theorem row_148109 : ordinaryPi (FullData.A.row (148109 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112141) := ⟨Elkies28.K28Z039.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148109 : Fin 149155) 1112141
    Elkies28.K28Z039.datum149.translatedRoot Elkies28.K28Z039.datum150.translatedRoot Elkies28.K28Z039.datum151.translatedRoot
    Elkies28.K28Z039.datum149.exponent Elkies28.K28Z039.datum150.exponent Elkies28.K28Z039.datum151.exponent
    Elkies28.K28Z039.datum149.root Elkies28.K28Z039.datum150.root Elkies28.K28Z039.datum151.root
    86566 86567 86568
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum149 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum149 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum149 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum150 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum150 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum150 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum151 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum151 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum151 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86568, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148109) =
      [(86566, 2), (86567, 2), (86568, 2)])

/-- Fully split scalar CSR row 148110, above 1112143. -/
theorem row_148110 : ordinaryPi (FullData.A.row (148110 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112143) := ⟨Elkies28.K28Z039.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148110 : Fin 149155) 1112143
    Elkies28.K28Z039.datum152.translatedRoot Elkies28.K28Z039.datum153.translatedRoot Elkies28.K28Z039.datum154.translatedRoot
    Elkies28.K28Z039.datum152.exponent Elkies28.K28Z039.datum153.exponent Elkies28.K28Z039.datum154.exponent
    Elkies28.K28Z039.datum152.root Elkies28.K28Z039.datum153.root Elkies28.K28Z039.datum154.root
    86569 86570 86571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum152 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum152 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum152 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum153 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum153 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum153 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum154 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum154 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum154 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148110) =
      [(86569, 2), (86570, 2), (86571, 2)])

/-- Fully split scalar CSR row 148111, above 1112323. -/
theorem row_148111 : ordinaryPi (FullData.A.row (148111 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112323) := ⟨Elkies28.K28Z039.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148111 : Fin 149155) 1112323
    Elkies28.K28Z039.datum160.translatedRoot Elkies28.K28Z039.datum161.translatedRoot Elkies28.K28Z039.datum162.translatedRoot
    Elkies28.K28Z039.datum160.exponent Elkies28.K28Z039.datum161.exponent Elkies28.K28Z039.datum162.exponent
    Elkies28.K28Z039.datum160.root Elkies28.K28Z039.datum161.root Elkies28.K28Z039.datum162.root
    86577 86578 86579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum160 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum160 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum160 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum161 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum161 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum161 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum162 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum162 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum162 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148111) =
      [(86577, 2), (86578, 2), (86579, 2)])

/-- Fully split scalar CSR row 148112, above 1112341. -/
theorem row_148112 : ordinaryPi (FullData.A.row (148112 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112341) := ⟨Elkies28.K28Z039.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148112 : Fin 149155) 1112341
    Elkies28.K28Z039.datum163.translatedRoot Elkies28.K28Z039.datum164.translatedRoot Elkies28.K28Z039.datum165.translatedRoot
    Elkies28.K28Z039.datum163.exponent Elkies28.K28Z039.datum164.exponent Elkies28.K28Z039.datum165.exponent
    Elkies28.K28Z039.datum163.root Elkies28.K28Z039.datum164.root Elkies28.K28Z039.datum165.root
    86580 86581 86582
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum163 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum163 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum163 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum164 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum164 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum164 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum165 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum165 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum165 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86582, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148112) =
      [(86580, 2), (86581, 2), (86582, 2)])

/-- Fully split scalar CSR row 148113, above 1112467. -/
theorem row_148113 : ordinaryPi (FullData.A.row (148113 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112467) := ⟨Elkies28.K28Z039.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148113 : Fin 149155) 1112467
    Elkies28.K28Z039.datum173.translatedRoot Elkies28.K28Z039.datum174.translatedRoot Elkies28.K28Z039.datum175.translatedRoot
    Elkies28.K28Z039.datum173.exponent Elkies28.K28Z039.datum174.exponent Elkies28.K28Z039.datum175.exponent
    Elkies28.K28Z039.datum173.root Elkies28.K28Z039.datum174.root Elkies28.K28Z039.datum175.root
    86590 86591 86592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum173 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum173 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum173 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum174 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum174 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum174 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum175 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum175 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum175 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148113) =
      [(86590, 2), (86591, 2), (86592, 2)])

/-- Fully split scalar CSR row 148114, above 1112549. -/
theorem row_148114 : ordinaryPi (FullData.A.row (148114 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112549) := ⟨Elkies28.K28Z039.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148114 : Fin 149155) 1112549
    Elkies28.K28Z039.datum180.translatedRoot Elkies28.K28Z039.datum181.translatedRoot Elkies28.K28Z039.datum182.translatedRoot
    Elkies28.K28Z039.datum180.exponent Elkies28.K28Z039.datum181.exponent Elkies28.K28Z039.datum182.exponent
    Elkies28.K28Z039.datum180.root Elkies28.K28Z039.datum181.root Elkies28.K28Z039.datum182.root
    86597 86598 86599
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum180 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum180 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum180 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum181 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum181 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum181 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum182 ∈ Elkies28.K28C432.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum182 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum182 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86599, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148114) =
      [(86597, 2), (86598, 2), (86599, 2)])

/-- Fully split scalar CSR row 148115, above 1112569. -/
theorem row_148115 : ordinaryPi (FullData.A.row (148115 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112569) := ⟨Elkies28.K28Z039.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148115 : Fin 149155) 1112569
    Elkies28.K28Z039.datum184.translatedRoot Elkies28.K28Z039.datum185.translatedRoot Elkies28.K28Z039.datum186.translatedRoot
    Elkies28.K28Z039.datum184.exponent Elkies28.K28Z039.datum185.exponent Elkies28.K28Z039.datum186.exponent
    Elkies28.K28Z039.datum184.root Elkies28.K28Z039.datum185.root Elkies28.K28Z039.datum186.root
    86601 86602 86603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum184 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum184 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum184 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum185 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum185 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum185 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum186 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum186 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum186 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148115) =
      [(86601, 2), (86602, 2), (86603, 2)])

/-- Fully split scalar CSR row 148116, above 1112611. -/
theorem row_148116 : ordinaryPi (FullData.A.row (148116 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112611) := ⟨Elkies28.K28Z039.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148116 : Fin 149155) 1112611
    Elkies28.K28Z039.datum188.translatedRoot Elkies28.K28Z039.datum189.translatedRoot Elkies28.K28Z039.datum190.translatedRoot
    Elkies28.K28Z039.datum188.exponent Elkies28.K28Z039.datum189.exponent Elkies28.K28Z039.datum190.exponent
    Elkies28.K28Z039.datum188.root Elkies28.K28Z039.datum189.root Elkies28.K28Z039.datum190.root
    86605 86606 86607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum188 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum188 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum188 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum189 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum189 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum189 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum190 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum190 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum190 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148116) =
      [(86605, 2), (86606, 2), (86607, 2)])

/-- Fully split scalar CSR row 148117, above 1112737. -/
theorem row_148117 : ordinaryPi (FullData.A.row (148117 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112737) := ⟨Elkies28.K28Z039.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148117 : Fin 149155) 1112737
    Elkies28.K28Z039.datum197.translatedRoot Elkies28.K28Z039.datum198.translatedRoot Elkies28.K28Z039.datum199.translatedRoot
    Elkies28.K28Z039.datum197.exponent Elkies28.K28Z039.datum198.exponent Elkies28.K28Z039.datum199.exponent
    Elkies28.K28Z039.datum197.root Elkies28.K28Z039.datum198.root Elkies28.K28Z039.datum199.root
    86614 86615 86616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum197 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum197 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum197 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum198 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum198 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum198 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum199 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum199 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum199 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148117) =
      [(86614, 2), (86615, 2), (86616, 2)])

/-- Fully split scalar CSR row 148118, above 1112821. -/
theorem row_148118 : ordinaryPi (FullData.A.row (148118 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112821) := ⟨Elkies28.K28Z039.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148118 : Fin 149155) 1112821
    Elkies28.K28Z039.datum203.translatedRoot Elkies28.K28Z039.datum204.translatedRoot Elkies28.K28Z039.datum205.translatedRoot
    Elkies28.K28Z039.datum203.exponent Elkies28.K28Z039.datum204.exponent Elkies28.K28Z039.datum205.exponent
    Elkies28.K28Z039.datum203.root Elkies28.K28Z039.datum204.root Elkies28.K28Z039.datum205.root
    86620 86621 86622
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum203 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum203 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum203 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum204 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum204 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum204 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum205 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum205 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum205 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86622, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148118) =
      [(86620, 2), (86621, 2), (86622, 2)])

/-- Fully split scalar CSR row 148119, above 1112831. -/
theorem row_148119 : ordinaryPi (FullData.A.row (148119 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112831) := ⟨Elkies28.K28Z039.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148119 : Fin 149155) 1112831
    Elkies28.K28Z039.datum207.translatedRoot Elkies28.K28Z039.datum208.translatedRoot Elkies28.K28Z039.datum209.translatedRoot
    Elkies28.K28Z039.datum207.exponent Elkies28.K28Z039.datum208.exponent Elkies28.K28Z039.datum209.exponent
    Elkies28.K28Z039.datum207.root Elkies28.K28Z039.datum208.root Elkies28.K28Z039.datum209.root
    86624 86625 86626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum207 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum207 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum207 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum208 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum208 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum208 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum209 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum209 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum209 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148119) =
      [(86624, 2), (86625, 2), (86626, 2)])

/-- Fully split scalar CSR row 148120, above 1112857. -/
theorem row_148120 : ordinaryPi (FullData.A.row (148120 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112857) := ⟨Elkies28.K28Z039.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148120 : Fin 149155) 1112857
    Elkies28.K28Z039.datum211.translatedRoot Elkies28.K28Z039.datum212.translatedRoot Elkies28.K28Z039.datum213.translatedRoot
    Elkies28.K28Z039.datum211.exponent Elkies28.K28Z039.datum212.exponent Elkies28.K28Z039.datum213.exponent
    Elkies28.K28Z039.datum211.root Elkies28.K28Z039.datum212.root Elkies28.K28Z039.datum213.root
    86628 86629 86630
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum211 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum211 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum211 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum212 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum212 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum212 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum213 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum213 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum213 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86630, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148120) =
      [(86628, 2), (86629, 2), (86630, 2)])

/-- Fully split scalar CSR row 148121, above 1112897. -/
theorem row_148121 : ordinaryPi (FullData.A.row (148121 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112897) := ⟨Elkies28.K28Z039.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148121 : Fin 149155) 1112897
    Elkies28.K28Z039.datum214.translatedRoot Elkies28.K28Z039.datum215.translatedRoot Elkies28.K28Z039.datum216.translatedRoot
    Elkies28.K28Z039.datum214.exponent Elkies28.K28Z039.datum215.exponent Elkies28.K28Z039.datum216.exponent
    Elkies28.K28Z039.datum214.root Elkies28.K28Z039.datum215.root Elkies28.K28Z039.datum216.root
    86631 86632 86633
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum214 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum214 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum214 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum215 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum215 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum215 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum216 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum216 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum216 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86633, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148121) =
      [(86631, 2), (86632, 2), (86633, 2)])

/-- Fully split scalar CSR row 148122, above 1112953. -/
theorem row_148122 : ordinaryPi (FullData.A.row (148122 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112953) := ⟨Elkies28.K28Z039.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148122 : Fin 149155) 1112953
    Elkies28.K28Z039.datum219.translatedRoot Elkies28.K28Z039.datum220.translatedRoot Elkies28.K28Z039.datum221.translatedRoot
    Elkies28.K28Z039.datum219.exponent Elkies28.K28Z039.datum220.exponent Elkies28.K28Z039.datum221.exponent
    Elkies28.K28Z039.datum219.root Elkies28.K28Z039.datum220.root Elkies28.K28Z039.datum221.root
    86636 86637 86638
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum219 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum219 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum219 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum220 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum220 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum220 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum221 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum221 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum221 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86638, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148122) =
      [(86636, 2), (86637, 2), (86638, 2)])

/-- Fully split scalar CSR row 148123, above 1112983. -/
theorem row_148123 : ordinaryPi (FullData.A.row (148123 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1112983) := ⟨Elkies28.K28Z039.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148123 : Fin 149155) 1112983
    Elkies28.K28Z039.datum222.translatedRoot Elkies28.K28Z039.datum223.translatedRoot Elkies28.K28Z039.datum224.translatedRoot
    Elkies28.K28Z039.datum222.exponent Elkies28.K28Z039.datum223.exponent Elkies28.K28Z039.datum224.exponent
    Elkies28.K28Z039.datum222.root Elkies28.K28Z039.datum223.root Elkies28.K28Z039.datum224.root
    86639 86640 86641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum222 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum222 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum222 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum223 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum223 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum223 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum224 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum224 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum224 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148123) =
      [(86639, 2), (86640, 2), (86641, 2)])

/-- Fully split scalar CSR row 148124, above 1113011. -/
theorem row_148124 : ordinaryPi (FullData.A.row (148124 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1113011) := ⟨Elkies28.K28Z039.datum225.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148124 : Fin 149155) 1113011
    Elkies28.K28Z039.datum225.translatedRoot Elkies28.K28Z039.datum226.translatedRoot Elkies28.K28Z039.datum227.translatedRoot
    Elkies28.K28Z039.datum225.exponent Elkies28.K28Z039.datum226.exponent Elkies28.K28Z039.datum227.exponent
    Elkies28.K28Z039.datum225.root Elkies28.K28Z039.datum226.root Elkies28.K28Z039.datum227.root
    86642 86643 86644
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum225 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum225 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum225 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum226 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum226 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum226 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum227 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum227 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum227 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86644, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148124) =
      [(86642, 2), (86643, 2), (86644, 2)])

/-- Fully split scalar CSR row 148125, above 1113157. -/
theorem row_148125 : ordinaryPi (FullData.A.row (148125 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1113157) := ⟨Elkies28.K28Z039.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148125 : Fin 149155) 1113157
    Elkies28.K28Z039.datum233.translatedRoot Elkies28.K28Z039.datum234.translatedRoot Elkies28.K28Z039.datum235.translatedRoot
    Elkies28.K28Z039.datum233.exponent Elkies28.K28Z039.datum234.exponent Elkies28.K28Z039.datum235.exponent
    Elkies28.K28Z039.datum233.root Elkies28.K28Z039.datum234.root Elkies28.K28Z039.datum235.root
    86650 86651 86652
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum233 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum233 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum233 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum234 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum234 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum234 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum235 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum235 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum235 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86652, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148125) =
      [(86650, 2), (86651, 2), (86652, 2)])

/-- Fully split scalar CSR row 148126, above 1113239. -/
theorem row_148126 : ordinaryPi (FullData.A.row (148126 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1113239) := ⟨Elkies28.K28Z039.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148126 : Fin 149155) 1113239
    Elkies28.K28Z039.datum241.translatedRoot Elkies28.K28Z039.datum242.translatedRoot Elkies28.K28Z039.datum243.translatedRoot
    Elkies28.K28Z039.datum241.exponent Elkies28.K28Z039.datum242.exponent Elkies28.K28Z039.datum243.exponent
    Elkies28.K28Z039.datum241.root Elkies28.K28Z039.datum242.root Elkies28.K28Z039.datum243.root
    86658 86659 86660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum241 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum241 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum241 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum242 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum242 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum242 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum243 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum243 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum243 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148126) =
      [(86658, 2), (86659, 2), (86660, 2)])

/-- Fully split scalar CSR row 148127, above 1113349. -/
theorem row_148127 : ordinaryPi (FullData.A.row (148127 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1113349) := ⟨Elkies28.K28Z039.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148127 : Fin 149155) 1113349
    Elkies28.K28Z039.datum248.translatedRoot Elkies28.K28Z039.datum249.translatedRoot Elkies28.K28Z039.datum250.translatedRoot
    Elkies28.K28Z039.datum248.exponent Elkies28.K28Z039.datum249.exponent Elkies28.K28Z039.datum250.exponent
    Elkies28.K28Z039.datum248.root Elkies28.K28Z039.datum249.root Elkies28.K28Z039.datum250.root
    86665 86666 86667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum248 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum248 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum248 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum249 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum249 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum249 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum250 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum250 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum250 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148127) =
      [(86665, 2), (86666, 2), (86667, 2)])

/-- Fully split scalar CSR row 148128, above 1113401. -/
theorem row_148128 : ordinaryPi (FullData.A.row (148128 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1113401) := ⟨Elkies28.K28Z039.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148128 : Fin 149155) 1113401
    Elkies28.K28Z039.datum251.translatedRoot Elkies28.K28Z039.datum252.translatedRoot Elkies28.K28Z039.datum253.translatedRoot
    Elkies28.K28Z039.datum251.exponent Elkies28.K28Z039.datum252.exponent Elkies28.K28Z039.datum253.exponent
    Elkies28.K28Z039.datum251.root Elkies28.K28Z039.datum252.root Elkies28.K28Z039.datum253.root
    86668 86669 86670
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum251 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum251 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum251 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum252 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum252 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum252 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum253 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum253 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum253 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86670, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148128) =
      [(86668, 2), (86669, 2), (86670, 2)])

/-- Fully split scalar CSR row 148129, above 1113509. -/
theorem row_148129 : ordinaryPi (FullData.A.row (148129 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1113509) := ⟨Elkies28.K28Z039.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148129 : Fin 149155) 1113509
    Elkies28.K28Z039.datum258.translatedRoot Elkies28.K28Z039.datum259.translatedRoot Elkies28.K28Z039.datum260.translatedRoot
    Elkies28.K28Z039.datum258.exponent Elkies28.K28Z039.datum259.exponent Elkies28.K28Z039.datum260.exponent
    Elkies28.K28Z039.datum258.root Elkies28.K28Z039.datum259.root Elkies28.K28Z039.datum260.root
    86675 86676 86677
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum258 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum258 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum258 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum259 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum259 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum259 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum260 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum260 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum260 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86677, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148129) =
      [(86675, 2), (86676, 2), (86677, 2)])

/-- Fully split scalar CSR row 148130, above 1113667. -/
theorem row_148130 : ordinaryPi (FullData.A.row (148130 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1113667) := ⟨Elkies28.K28Z039.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148130 : Fin 149155) 1113667
    Elkies28.K28Z039.datum268.translatedRoot Elkies28.K28Z039.datum269.translatedRoot Elkies28.K28Z039.datum270.translatedRoot
    Elkies28.K28Z039.datum268.exponent Elkies28.K28Z039.datum269.exponent Elkies28.K28Z039.datum270.exponent
    Elkies28.K28Z039.datum268.root Elkies28.K28Z039.datum269.root Elkies28.K28Z039.datum270.root
    86685 86686 86687
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum268 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum268 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum268 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum269 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum269 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum269 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum270 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum270 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum270 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86687, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148130) =
      [(86685, 2), (86686, 2), (86687, 2)])

/-- Fully split scalar CSR row 148131, above 1113703. -/
theorem row_148131 : ordinaryPi (FullData.A.row (148131 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1113703) := ⟨Elkies28.K28Z039.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148131 : Fin 149155) 1113703
    Elkies28.K28Z039.datum271.translatedRoot Elkies28.K28Z039.datum272.translatedRoot Elkies28.K28Z039.datum273.translatedRoot
    Elkies28.K28Z039.datum271.exponent Elkies28.K28Z039.datum272.exponent Elkies28.K28Z039.datum273.exponent
    Elkies28.K28Z039.datum271.root Elkies28.K28Z039.datum272.root Elkies28.K28Z039.datum273.root
    86688 86689 86690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum271 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum271 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum271 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum272 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum272 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum272 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum273 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum273 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum273 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148131) =
      [(86688, 2), (86689, 2), (86690, 2)])

/-- Fully split scalar CSR row 148132, above 1113887. -/
theorem row_148132 : ordinaryPi (FullData.A.row (148132 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1113887) := ⟨Elkies28.K28Z039.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148132 : Fin 149155) 1113887
    Elkies28.K28Z039.datum281.translatedRoot Elkies28.K28Z039.datum282.translatedRoot Elkies28.K28Z039.datum283.translatedRoot
    Elkies28.K28Z039.datum281.exponent Elkies28.K28Z039.datum282.exponent Elkies28.K28Z039.datum283.exponent
    Elkies28.K28Z039.datum281.root Elkies28.K28Z039.datum282.root Elkies28.K28Z039.datum283.root
    86698 86699 86700
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum281 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum281 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum281 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum282 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum282 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum282 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum283 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum283 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum283 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86700, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148132) =
      [(86698, 2), (86699, 2), (86700, 2)])

/-- Fully split scalar CSR row 148133, above 1113949. -/
theorem row_148133 : ordinaryPi (FullData.A.row (148133 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1113949) := ⟨Elkies28.K28Z039.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148133 : Fin 149155) 1113949
    Elkies28.K28Z039.datum286.translatedRoot Elkies28.K28Z039.datum287.translatedRoot Elkies28.K28Z039.datum288.translatedRoot
    Elkies28.K28Z039.datum286.exponent Elkies28.K28Z039.datum287.exponent Elkies28.K28Z039.datum288.exponent
    Elkies28.K28Z039.datum286.root Elkies28.K28Z039.datum287.root Elkies28.K28Z039.datum288.root
    86703 86704 86705
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum286 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum286 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum286 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum287 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum287 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum287 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum288 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum288 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum288 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86705, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148133) =
      [(86703, 2), (86704, 2), (86705, 2)])

/-- Fully split scalar CSR row 148134, above 1114031. -/
theorem row_148134 : ordinaryPi (FullData.A.row (148134 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1114031) := ⟨Elkies28.K28Z039.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148134 : Fin 149155) 1114031
    Elkies28.K28Z039.datum293.translatedRoot Elkies28.K28Z039.datum294.translatedRoot Elkies28.K28Z039.datum295.translatedRoot
    Elkies28.K28Z039.datum293.exponent Elkies28.K28Z039.datum294.exponent Elkies28.K28Z039.datum295.exponent
    Elkies28.K28Z039.datum293.root Elkies28.K28Z039.datum294.root Elkies28.K28Z039.datum295.root
    86710 86711 86712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum293 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum293 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum293 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum294 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum294 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum294 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum295 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum295 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum295 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148134) =
      [(86710, 2), (86711, 2), (86712, 2)])

/-- Fully split scalar CSR row 148135, above 1114049. -/
theorem row_148135 : ordinaryPi (FullData.A.row (148135 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1114049) := ⟨Elkies28.K28Z039.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148135 : Fin 149155) 1114049
    Elkies28.K28Z039.datum298.translatedRoot Elkies28.K28Z039.datum299.translatedRoot Elkies28.K28Z039.datum300.translatedRoot
    Elkies28.K28Z039.datum298.exponent Elkies28.K28Z039.datum299.exponent Elkies28.K28Z039.datum300.exponent
    Elkies28.K28Z039.datum298.root Elkies28.K28Z039.datum299.root Elkies28.K28Z039.datum300.root
    86715 86716 86717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum298 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum298 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum298 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum299 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum299 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum299 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum300 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum300 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum300 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148135) =
      [(86715, 2), (86716, 2), (86717, 2)])

/-- Fully split scalar CSR row 148136, above 1114273. -/
theorem row_148136 : ordinaryPi (FullData.A.row (148136 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1114273) := ⟨Elkies28.K28Z039.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148136 : Fin 149155) 1114273
    Elkies28.K28Z039.datum305.translatedRoot Elkies28.K28Z039.datum306.translatedRoot Elkies28.K28Z039.datum307.translatedRoot
    Elkies28.K28Z039.datum305.exponent Elkies28.K28Z039.datum306.exponent Elkies28.K28Z039.datum307.exponent
    Elkies28.K28Z039.datum305.root Elkies28.K28Z039.datum306.root Elkies28.K28Z039.datum307.root
    86722 86723 86724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum305 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum305 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum305 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum306 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum306 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum306 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum307 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum307 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum307 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148136) =
      [(86722, 2), (86723, 2), (86724, 2)])

/-- Fully split scalar CSR row 148137, above 1114301. -/
theorem row_148137 : ordinaryPi (FullData.A.row (148137 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1114301) := ⟨Elkies28.K28Z039.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148137 : Fin 149155) 1114301
    Elkies28.K28Z039.datum308.translatedRoot Elkies28.K28Z039.datum309.translatedRoot Elkies28.K28Z039.datum310.translatedRoot
    Elkies28.K28Z039.datum308.exponent Elkies28.K28Z039.datum309.exponent Elkies28.K28Z039.datum310.exponent
    Elkies28.K28Z039.datum308.root Elkies28.K28Z039.datum309.root Elkies28.K28Z039.datum310.root
    86725 86726 86727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum308 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum308 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum308 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum309 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum309 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum309 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum310 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum310 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum310 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148137) =
      [(86725, 2), (86726, 2), (86727, 2)])

/-- Fully split scalar CSR row 148138, above 1114381. -/
theorem row_148138 : ordinaryPi (FullData.A.row (148138 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1114381) := ⟨Elkies28.K28Z039.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148138 : Fin 149155) 1114381
    Elkies28.K28Z039.datum312.translatedRoot Elkies28.K28Z039.datum313.translatedRoot Elkies28.K28Z039.datum314.translatedRoot
    Elkies28.K28Z039.datum312.exponent Elkies28.K28Z039.datum313.exponent Elkies28.K28Z039.datum314.exponent
    Elkies28.K28Z039.datum312.root Elkies28.K28Z039.datum313.root Elkies28.K28Z039.datum314.root
    86729 86730 86731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum312 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum312 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum312 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum313 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum313 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum313 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum314 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum314 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum314 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148138) =
      [(86729, 2), (86730, 2), (86731, 2)])

/-- Fully split scalar CSR row 148139, above 1114447. -/
theorem row_148139 : ordinaryPi (FullData.A.row (148139 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1114447) := ⟨Elkies28.K28Z039.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148139 : Fin 149155) 1114447
    Elkies28.K28Z039.datum317.translatedRoot Elkies28.K28Z039.datum318.translatedRoot Elkies28.K28Z039.datum319.translatedRoot
    Elkies28.K28Z039.datum317.exponent Elkies28.K28Z039.datum318.exponent Elkies28.K28Z039.datum319.exponent
    Elkies28.K28Z039.datum317.root Elkies28.K28Z039.datum318.root Elkies28.K28Z039.datum319.root
    86734 86735 86736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum317 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum317 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum317 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum318 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum318 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum318 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum319 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum319 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum319 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148139) =
      [(86734, 2), (86735, 2), (86736, 2)])

/-- Fully split scalar CSR row 148140, above 1114541. -/
theorem row_148140 : ordinaryPi (FullData.A.row (148140 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1114541) := ⟨Elkies28.K28Z039.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148140 : Fin 149155) 1114541
    Elkies28.K28Z039.datum323.translatedRoot Elkies28.K28Z039.datum324.translatedRoot Elkies28.K28Z039.datum325.translatedRoot
    Elkies28.K28Z039.datum323.exponent Elkies28.K28Z039.datum324.exponent Elkies28.K28Z039.datum325.exponent
    Elkies28.K28Z039.datum323.root Elkies28.K28Z039.datum324.root Elkies28.K28Z039.datum325.root
    86740 86741 86742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum323 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum323 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum323 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum324 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum324 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum324 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum325 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum325 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum325 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148140) =
      [(86740, 2), (86741, 2), (86742, 2)])

/-- Fully split scalar CSR row 148141, above 1114613. -/
theorem row_148141 : ordinaryPi (FullData.A.row (148141 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1114613) := ⟨Elkies28.K28Z039.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148141 : Fin 149155) 1114613
    Elkies28.K28Z039.datum331.translatedRoot Elkies28.K28Z039.datum332.translatedRoot Elkies28.K28Z039.datum333.translatedRoot
    Elkies28.K28Z039.datum331.exponent Elkies28.K28Z039.datum332.exponent Elkies28.K28Z039.datum333.exponent
    Elkies28.K28Z039.datum331.root Elkies28.K28Z039.datum332.root Elkies28.K28Z039.datum333.root
    86748 86749 86750
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum331 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum331 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum331 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum332 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum332 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum332 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum333 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum333 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum333 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86750, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148141) =
      [(86748, 2), (86749, 2), (86750, 2)])

/-- Fully split scalar CSR row 148142, above 1114657. -/
theorem row_148142 : ordinaryPi (FullData.A.row (148142 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1114657) := ⟨Elkies28.K28Z039.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148142 : Fin 149155) 1114657
    Elkies28.K28Z039.datum335.translatedRoot Elkies28.K28Z039.datum336.translatedRoot Elkies28.K28Z039.datum337.translatedRoot
    Elkies28.K28Z039.datum335.exponent Elkies28.K28Z039.datum336.exponent Elkies28.K28Z039.datum337.exponent
    Elkies28.K28Z039.datum335.root Elkies28.K28Z039.datum336.root Elkies28.K28Z039.datum337.root
    86752 86753 86754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum335 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum335 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum335 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum336 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum336 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum336 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum337 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum337 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum337 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148142) =
      [(86752, 2), (86753, 2), (86754, 2)])

/-- Fully split scalar CSR row 148143, above 1114801. -/
theorem row_148143 : ordinaryPi (FullData.A.row (148143 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1114801) := ⟨Elkies28.K28Z039.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148143 : Fin 149155) 1114801
    Elkies28.K28Z039.datum341.translatedRoot Elkies28.K28Z039.datum342.translatedRoot Elkies28.K28Z039.datum343.translatedRoot
    Elkies28.K28Z039.datum341.exponent Elkies28.K28Z039.datum342.exponent Elkies28.K28Z039.datum343.exponent
    Elkies28.K28Z039.datum341.root Elkies28.K28Z039.datum342.root Elkies28.K28Z039.datum343.root
    86758 86759 86760
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum341 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum341 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum341 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum342 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum342 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum342 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum343 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum343 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum343 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86760, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148143) =
      [(86758, 2), (86759, 2), (86760, 2)])

/-- Fully split scalar CSR row 148144, above 1114859. -/
theorem row_148144 : ordinaryPi (FullData.A.row (148144 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1114859) := ⟨Elkies28.K28Z039.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148144 : Fin 149155) 1114859
    Elkies28.K28Z039.datum348.translatedRoot Elkies28.K28Z039.datum349.translatedRoot Elkies28.K28Z039.datum350.translatedRoot
    Elkies28.K28Z039.datum348.exponent Elkies28.K28Z039.datum349.exponent Elkies28.K28Z039.datum350.exponent
    Elkies28.K28Z039.datum348.root Elkies28.K28Z039.datum349.root Elkies28.K28Z039.datum350.root
    86765 86766 86767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum348 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum348 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum348 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum349 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum349 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum349 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum350 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum350 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum350 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148144) =
      [(86765, 2), (86766, 2), (86767, 2)])

/-- Fully split scalar CSR row 148145, above 1114937. -/
theorem row_148145 : ordinaryPi (FullData.A.row (148145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1114937) := ⟨Elkies28.K28Z039.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148145 : Fin 149155) 1114937
    Elkies28.K28Z039.datum353.translatedRoot Elkies28.K28Z039.datum354.translatedRoot Elkies28.K28Z039.datum355.translatedRoot
    Elkies28.K28Z039.datum353.exponent Elkies28.K28Z039.datum354.exponent Elkies28.K28Z039.datum355.exponent
    Elkies28.K28Z039.datum353.root Elkies28.K28Z039.datum354.root Elkies28.K28Z039.datum355.root
    86770 86771 86772
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum353 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum353 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum353 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum354 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum354 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum354 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum355 ∈ Elkies28.K28C433.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum355 ∈ Elkies28.K28T00N054.rawData := by
        rw [Elkies28.K28T00N054.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum355 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨86772, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148145) =
      [(86770, 2), (86771, 2), (86772, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
