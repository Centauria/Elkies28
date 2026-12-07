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
/-- Fully split scalar CSR row 146846, above 1007459. -/
theorem row_146846 : ordinaryPi (FullData.A.row (146846 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1007459) := ⟨Elkies28.K28Z031.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146846 : Fin 149155) 1007459
    Elkies28.K28Z031.datum571.translatedRoot Elkies28.K28Z031.datum572.translatedRoot Elkies28.K28Z031.datum573.translatedRoot
    Elkies28.K28Z031.datum571.exponent Elkies28.K28Z031.datum572.exponent Elkies28.K28Z031.datum573.exponent
    Elkies28.K28Z031.datum571.root Elkies28.K28Z031.datum572.root Elkies28.K28Z031.datum573.root
    78988 78989 78990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum571 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum571 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum571 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum572 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum572 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum572 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum573 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum573 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum573 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146846) =
      [(78988, 2), (78989, 2), (78990, 2)])

/-- Fully split scalar CSR row 146847, above 1007683. -/
theorem row_146847 : ordinaryPi (FullData.A.row (146847 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1007683) := ⟨Elkies28.K28Z031.datum581.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146847 : Fin 149155) 1007683
    Elkies28.K28Z031.datum581.translatedRoot Elkies28.K28Z031.datum582.translatedRoot Elkies28.K28Z031.datum583.translatedRoot
    Elkies28.K28Z031.datum581.exponent Elkies28.K28Z031.datum582.exponent Elkies28.K28Z031.datum583.exponent
    Elkies28.K28Z031.datum581.root Elkies28.K28Z031.datum582.root Elkies28.K28Z031.datum583.root
    78998 78999 79000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum581 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum581 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum581 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum582 ∈ Elkies28.K28C394.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum582 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum582 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨78999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum583 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum583 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum583 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146847) =
      [(78998, 2), (78999, 2), (79000, 2)])

/-- Fully split scalar CSR row 146848, above 1007711. -/
theorem row_146848 : ordinaryPi (FullData.A.row (146848 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1007711) := ⟨Elkies28.K28Z031.datum585.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146848 : Fin 149155) 1007711
    Elkies28.K28Z031.datum585.translatedRoot Elkies28.K28Z031.datum586.translatedRoot Elkies28.K28Z031.datum587.translatedRoot
    Elkies28.K28Z031.datum585.exponent Elkies28.K28Z031.datum586.exponent Elkies28.K28Z031.datum587.exponent
    Elkies28.K28Z031.datum585.root Elkies28.K28Z031.datum586.root Elkies28.K28Z031.datum587.root
    79002 79003 79004
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum585 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum585 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum585 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum586 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum586 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum586 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum587 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum587 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum587 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79004, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146848) =
      [(79002, 2), (79003, 2), (79004, 2)])

/-- Fully split scalar CSR row 146849, above 1007719. -/
theorem row_146849 : ordinaryPi (FullData.A.row (146849 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1007719) := ⟨Elkies28.K28Z031.datum588.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146849 : Fin 149155) 1007719
    Elkies28.K28Z031.datum588.translatedRoot Elkies28.K28Z031.datum589.translatedRoot Elkies28.K28Z031.datum590.translatedRoot
    Elkies28.K28Z031.datum588.exponent Elkies28.K28Z031.datum589.exponent Elkies28.K28Z031.datum590.exponent
    Elkies28.K28Z031.datum588.root Elkies28.K28Z031.datum589.root Elkies28.K28Z031.datum590.root
    79005 79006 79007
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum588 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum588 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum588 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum589 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum589 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum589 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum590 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum590 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum590 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79007, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146849) =
      [(79005, 2), (79006, 2), (79007, 2)])

/-- Fully split scalar CSR row 146850, above 1007723. -/
theorem row_146850 : ordinaryPi (FullData.A.row (146850 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1007723) := ⟨Elkies28.K28Z031.datum591.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146850 : Fin 149155) 1007723
    Elkies28.K28Z031.datum591.translatedRoot Elkies28.K28Z031.datum592.translatedRoot Elkies28.K28Z031.datum593.translatedRoot
    Elkies28.K28Z031.datum591.exponent Elkies28.K28Z031.datum592.exponent Elkies28.K28Z031.datum593.exponent
    Elkies28.K28Z031.datum591.root Elkies28.K28Z031.datum592.root Elkies28.K28Z031.datum593.root
    79008 79009 79010
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum591 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum591 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum591 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum592 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum592 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum592 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum593 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum593 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum593 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79010, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146850) =
      [(79008, 2), (79009, 2), (79010, 2)])

/-- Fully split scalar CSR row 146851, above 1007749. -/
theorem row_146851 : ordinaryPi (FullData.A.row (146851 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1007749) := ⟨Elkies28.K28Z031.datum595.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146851 : Fin 149155) 1007749
    Elkies28.K28Z031.datum595.translatedRoot Elkies28.K28Z031.datum596.translatedRoot Elkies28.K28Z031.datum597.translatedRoot
    Elkies28.K28Z031.datum595.exponent Elkies28.K28Z031.datum596.exponent Elkies28.K28Z031.datum597.exponent
    Elkies28.K28Z031.datum595.root Elkies28.K28Z031.datum596.root Elkies28.K28Z031.datum597.root
    79012 79013 79014
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum595 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum595 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum595 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum596 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum596 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum596 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum597 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum597 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum597 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79014, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146851) =
      [(79012, 2), (79013, 2), (79014, 2)])

/-- Fully split scalar CSR row 146852, above 1007873. -/
theorem row_146852 : ordinaryPi (FullData.A.row (146852 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1007873) := ⟨Elkies28.K28Z031.datum606.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146852 : Fin 149155) 1007873
    Elkies28.K28Z031.datum606.translatedRoot Elkies28.K28Z031.datum607.translatedRoot Elkies28.K28Z031.datum608.translatedRoot
    Elkies28.K28Z031.datum606.exponent Elkies28.K28Z031.datum607.exponent Elkies28.K28Z031.datum608.exponent
    Elkies28.K28Z031.datum606.root Elkies28.K28Z031.datum607.root Elkies28.K28Z031.datum608.root
    79023 79024 79025
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum606 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum606 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum606 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum607 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum607 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum607 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum608 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum608 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum608 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79025, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146852) =
      [(79023, 2), (79024, 2), (79025, 2)])

/-- Fully split scalar CSR row 146853, above 1008013. -/
theorem row_146853 : ordinaryPi (FullData.A.row (146853 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1008013) := ⟨Elkies28.K28Z031.datum615.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146853 : Fin 149155) 1008013
    Elkies28.K28Z031.datum615.translatedRoot Elkies28.K28Z031.datum616.translatedRoot Elkies28.K28Z031.datum617.translatedRoot
    Elkies28.K28Z031.datum615.exponent Elkies28.K28Z031.datum616.exponent Elkies28.K28Z031.datum617.exponent
    Elkies28.K28Z031.datum615.root Elkies28.K28Z031.datum616.root Elkies28.K28Z031.datum617.root
    79032 79033 79034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum615 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum615 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum615 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum616 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum616 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum616 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum617 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum617 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum617 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146853) =
      [(79032, 2), (79033, 2), (79034, 2)])

/-- Fully split scalar CSR row 146854, above 1008041. -/
theorem row_146854 : ordinaryPi (FullData.A.row (146854 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1008041) := ⟨Elkies28.K28Z031.datum621.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146854 : Fin 149155) 1008041
    Elkies28.K28Z031.datum621.translatedRoot Elkies28.K28Z031.datum622.translatedRoot Elkies28.K28Z031.datum623.translatedRoot
    Elkies28.K28Z031.datum621.exponent Elkies28.K28Z031.datum622.exponent Elkies28.K28Z031.datum623.exponent
    Elkies28.K28Z031.datum621.root Elkies28.K28Z031.datum622.root Elkies28.K28Z031.datum623.root
    79038 79039 79040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum621 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum621 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum621 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum622 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum622 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum622 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum623 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum623 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum623 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146854) =
      [(79038, 2), (79039, 2), (79040, 2)])

/-- Fully split scalar CSR row 146855, above 1008101. -/
theorem row_146855 : ordinaryPi (FullData.A.row (146855 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1008101) := ⟨Elkies28.K28Z031.datum625.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146855 : Fin 149155) 1008101
    Elkies28.K28Z031.datum625.translatedRoot Elkies28.K28Z031.datum626.translatedRoot Elkies28.K28Z031.datum627.translatedRoot
    Elkies28.K28Z031.datum625.exponent Elkies28.K28Z031.datum626.exponent Elkies28.K28Z031.datum627.exponent
    Elkies28.K28Z031.datum625.root Elkies28.K28Z031.datum626.root Elkies28.K28Z031.datum627.root
    79042 79043 79044
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum625 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum625 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum625 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum626 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum626 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum626 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum627 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum627 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum627 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79044, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146855) =
      [(79042, 2), (79043, 2), (79044, 2)])

/-- Fully split scalar CSR row 146856, above 1008131. -/
theorem row_146856 : ordinaryPi (FullData.A.row (146856 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1008131) := ⟨Elkies28.K28Z031.datum628.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146856 : Fin 149155) 1008131
    Elkies28.K28Z031.datum628.translatedRoot Elkies28.K28Z031.datum629.translatedRoot Elkies28.K28Z031.datum630.translatedRoot
    Elkies28.K28Z031.datum628.exponent Elkies28.K28Z031.datum629.exponent Elkies28.K28Z031.datum630.exponent
    Elkies28.K28Z031.datum628.root Elkies28.K28Z031.datum629.root Elkies28.K28Z031.datum630.root
    79045 79046 79047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum628 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum628 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum628 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum629 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum629 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum629 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum630 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum630 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum630 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146856) =
      [(79045, 2), (79046, 2), (79047, 2)])

/-- Fully split scalar CSR row 146857, above 1008347. -/
theorem row_146857 : ordinaryPi (FullData.A.row (146857 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1008347) := ⟨Elkies28.K28Z031.datum642.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146857 : Fin 149155) 1008347
    Elkies28.K28Z031.datum642.translatedRoot Elkies28.K28Z031.datum643.translatedRoot Elkies28.K28Z031.datum644.translatedRoot
    Elkies28.K28Z031.datum642.exponent Elkies28.K28Z031.datum643.exponent Elkies28.K28Z031.datum644.exponent
    Elkies28.K28Z031.datum642.root Elkies28.K28Z031.datum643.root Elkies28.K28Z031.datum644.root
    79059 79060 79061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum642 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum642 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum642 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum643 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum643 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum643 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum644 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum644 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum644 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146857) =
      [(79059, 2), (79060, 2), (79061, 2)])

/-- Fully split scalar CSR row 146858, above 1008503. -/
theorem row_146858 : ordinaryPi (FullData.A.row (146858 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1008503) := ⟨Elkies28.K28Z031.datum655.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146858 : Fin 149155) 1008503
    Elkies28.K28Z031.datum655.translatedRoot Elkies28.K28Z031.datum656.translatedRoot Elkies28.K28Z031.datum657.translatedRoot
    Elkies28.K28Z031.datum655.exponent Elkies28.K28Z031.datum656.exponent Elkies28.K28Z031.datum657.exponent
    Elkies28.K28Z031.datum655.root Elkies28.K28Z031.datum656.root Elkies28.K28Z031.datum657.root
    79072 79073 79074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum655 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum655 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum655 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum656 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum656 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum656 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum657 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum657 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum657 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146858) =
      [(79072, 2), (79073, 2), (79074, 2)])

/-- Fully split scalar CSR row 146859, above 1008607. -/
theorem row_146859 : ordinaryPi (FullData.A.row (146859 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1008607) := ⟨Elkies28.K28Z031.datum663.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146859 : Fin 149155) 1008607
    Elkies28.K28Z031.datum663.translatedRoot Elkies28.K28Z031.datum664.translatedRoot Elkies28.K28Z031.datum665.translatedRoot
    Elkies28.K28Z031.datum663.exponent Elkies28.K28Z031.datum664.exponent Elkies28.K28Z031.datum665.exponent
    Elkies28.K28Z031.datum663.root Elkies28.K28Z031.datum664.root Elkies28.K28Z031.datum665.root
    79080 79081 79082
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum663 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum663 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum663 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum664 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum664 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum664 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum665 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum665 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum665 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79082, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146859) =
      [(79080, 2), (79081, 2), (79082, 2)])

/-- Fully split scalar CSR row 146860, above 1008659. -/
theorem row_146860 : ordinaryPi (FullData.A.row (146860 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1008659) := ⟨Elkies28.K28Z031.datum667.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146860 : Fin 149155) 1008659
    Elkies28.K28Z031.datum667.translatedRoot Elkies28.K28Z031.datum668.translatedRoot Elkies28.K28Z031.datum669.translatedRoot
    Elkies28.K28Z031.datum667.exponent Elkies28.K28Z031.datum668.exponent Elkies28.K28Z031.datum669.exponent
    Elkies28.K28Z031.datum667.root Elkies28.K28Z031.datum668.root Elkies28.K28Z031.datum669.root
    79084 79085 79086
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum667 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum667 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum667 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum668 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum668 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum668 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum669 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum669 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum669 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79086, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146860) =
      [(79084, 2), (79085, 2), (79086, 2)])

/-- Fully split scalar CSR row 146861, above 1008773. -/
theorem row_146861 : ordinaryPi (FullData.A.row (146861 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1008773) := ⟨Elkies28.K28Z031.datum672.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146861 : Fin 149155) 1008773
    Elkies28.K28Z031.datum672.translatedRoot Elkies28.K28Z031.datum673.translatedRoot Elkies28.K28Z031.datum674.translatedRoot
    Elkies28.K28Z031.datum672.exponent Elkies28.K28Z031.datum673.exponent Elkies28.K28Z031.datum674.exponent
    Elkies28.K28Z031.datum672.root Elkies28.K28Z031.datum673.root Elkies28.K28Z031.datum674.root
    79089 79090 79091
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum672 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum672 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum672 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum673 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum673 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum673 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum674 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum674 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum674 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79091, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146861) =
      [(79089, 2), (79090, 2), (79091, 2)])

/-- Fully split scalar CSR row 146862, above 1008779. -/
theorem row_146862 : ordinaryPi (FullData.A.row (146862 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1008779) := ⟨Elkies28.K28Z031.datum675.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146862 : Fin 149155) 1008779
    Elkies28.K28Z031.datum675.translatedRoot Elkies28.K28Z031.datum676.translatedRoot Elkies28.K28Z031.datum677.translatedRoot
    Elkies28.K28Z031.datum675.exponent Elkies28.K28Z031.datum676.exponent Elkies28.K28Z031.datum677.exponent
    Elkies28.K28Z031.datum675.root Elkies28.K28Z031.datum676.root Elkies28.K28Z031.datum677.root
    79092 79093 79094
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum675 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum675 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum675 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum676 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum676 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum676 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum677 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum677 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum677 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79094, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146862) =
      [(79092, 2), (79093, 2), (79094, 2)])

/-- Fully split scalar CSR row 146863, above 1008829. -/
theorem row_146863 : ordinaryPi (FullData.A.row (146863 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1008829) := ⟨Elkies28.K28Z031.datum680.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146863 : Fin 149155) 1008829
    Elkies28.K28Z031.datum680.translatedRoot Elkies28.K28Z031.datum681.translatedRoot Elkies28.K28Z031.datum682.translatedRoot
    Elkies28.K28Z031.datum680.exponent Elkies28.K28Z031.datum681.exponent Elkies28.K28Z031.datum682.exponent
    Elkies28.K28Z031.datum680.root Elkies28.K28Z031.datum681.root Elkies28.K28Z031.datum682.root
    79097 79098 79099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum680 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum680 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum680 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum681 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum681 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum681 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum682 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum682 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum682 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146863) =
      [(79097, 2), (79098, 2), (79099, 2)])

/-- Fully split scalar CSR row 146864, above 1009037. -/
theorem row_146864 : ordinaryPi (FullData.A.row (146864 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1009037) := ⟨Elkies28.K28Z031.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146864 : Fin 149155) 1009037
    Elkies28.K28Z031.datum692.translatedRoot Elkies28.K28Z031.datum693.translatedRoot Elkies28.K28Z031.datum694.translatedRoot
    Elkies28.K28Z031.datum692.exponent Elkies28.K28Z031.datum693.exponent Elkies28.K28Z031.datum694.exponent
    Elkies28.K28Z031.datum692.root Elkies28.K28Z031.datum693.root Elkies28.K28Z031.datum694.root
    79109 79110 79111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum692 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum692 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum692 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum693 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum693 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum693 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum694 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum694 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum694 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146864) =
      [(79109, 2), (79110, 2), (79111, 2)])

/-- Fully split scalar CSR row 146865, above 1009189. -/
theorem row_146865 : ordinaryPi (FullData.A.row (146865 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1009189) := ⟨Elkies28.K28Z031.datum699.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146865 : Fin 149155) 1009189
    Elkies28.K28Z031.datum699.translatedRoot Elkies28.K28Z031.datum700.translatedRoot Elkies28.K28Z031.datum701.translatedRoot
    Elkies28.K28Z031.datum699.exponent Elkies28.K28Z031.datum700.exponent Elkies28.K28Z031.datum701.exponent
    Elkies28.K28Z031.datum699.root Elkies28.K28Z031.datum700.root Elkies28.K28Z031.datum701.root
    79116 79117 79118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum699 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum699 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum699 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum700 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum700 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum700 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum701 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum701 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum701 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146865) =
      [(79116, 2), (79117, 2), (79118, 2)])

/-- Fully split scalar CSR row 146866, above 1009199. -/
theorem row_146866 : ordinaryPi (FullData.A.row (146866 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1009199) := ⟨Elkies28.K28Z031.datum703.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146866 : Fin 149155) 1009199
    Elkies28.K28Z031.datum703.translatedRoot Elkies28.K28Z031.datum704.translatedRoot Elkies28.K28Z031.datum705.translatedRoot
    Elkies28.K28Z031.datum703.exponent Elkies28.K28Z031.datum704.exponent Elkies28.K28Z031.datum705.exponent
    Elkies28.K28Z031.datum703.root Elkies28.K28Z031.datum704.root Elkies28.K28Z031.datum705.root
    79120 79121 79122
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum703 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum703 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum703 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum704 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum704 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum704 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum705 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum705 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum705 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79122, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146866) =
      [(79120, 2), (79121, 2), (79122, 2)])

/-- Fully split scalar CSR row 146867, above 1009259. -/
theorem row_146867 : ordinaryPi (FullData.A.row (146867 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1009259) := ⟨Elkies28.K28Z031.datum708.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146867 : Fin 149155) 1009259
    Elkies28.K28Z031.datum708.translatedRoot Elkies28.K28Z031.datum709.translatedRoot Elkies28.K28Z031.datum710.translatedRoot
    Elkies28.K28Z031.datum708.exponent Elkies28.K28Z031.datum709.exponent Elkies28.K28Z031.datum710.exponent
    Elkies28.K28Z031.datum708.root Elkies28.K28Z031.datum709.root Elkies28.K28Z031.datum710.root
    79125 79126 79127
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum708 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum708 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum708 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum709 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum709 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum709 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum710 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum710 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum710 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79127, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146867) =
      [(79125, 2), (79126, 2), (79127, 2)])

/-- Fully split scalar CSR row 146868, above 1009319. -/
theorem row_146868 : ordinaryPi (FullData.A.row (146868 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1009319) := ⟨Elkies28.K28Z031.datum714.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146868 : Fin 149155) 1009319
    Elkies28.K28Z031.datum714.translatedRoot Elkies28.K28Z031.datum715.translatedRoot Elkies28.K28Z031.datum716.translatedRoot
    Elkies28.K28Z031.datum714.exponent Elkies28.K28Z031.datum715.exponent Elkies28.K28Z031.datum716.exponent
    Elkies28.K28Z031.datum714.root Elkies28.K28Z031.datum715.root Elkies28.K28Z031.datum716.root
    79131 79132 79133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum714 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum714 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum714 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum715 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum715 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum715 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum716 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum716 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum716 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146868) =
      [(79131, 2), (79132, 2), (79133, 2)])

/-- Fully split scalar CSR row 146869, above 1009727. -/
theorem row_146869 : ordinaryPi (FullData.A.row (146869 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1009727) := ⟨Elkies28.K28Z031.datum740.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146869 : Fin 149155) 1009727
    Elkies28.K28Z031.datum740.translatedRoot Elkies28.K28Z031.datum741.translatedRoot Elkies28.K28Z031.datum742.translatedRoot
    Elkies28.K28Z031.datum740.exponent Elkies28.K28Z031.datum741.exponent Elkies28.K28Z031.datum742.exponent
    Elkies28.K28Z031.datum740.root Elkies28.K28Z031.datum741.root Elkies28.K28Z031.datum742.root
    79157 79158 79159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum740 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum740 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum740 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum741 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum741 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum741 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum742 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum742 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum742 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146869) =
      [(79157, 2), (79158, 2), (79159, 2)])

/-- Fully split scalar CSR row 146870, above 1009781. -/
theorem row_146870 : ordinaryPi (FullData.A.row (146870 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1009781) := ⟨Elkies28.K28Z031.datum744.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146870 : Fin 149155) 1009781
    Elkies28.K28Z031.datum744.translatedRoot Elkies28.K28Z031.datum745.translatedRoot Elkies28.K28Z031.datum746.translatedRoot
    Elkies28.K28Z031.datum744.exponent Elkies28.K28Z031.datum745.exponent Elkies28.K28Z031.datum746.exponent
    Elkies28.K28Z031.datum744.root Elkies28.K28Z031.datum745.root Elkies28.K28Z031.datum746.root
    79161 79162 79163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum744 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum744 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum744 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum745 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum745 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum745 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum746 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum746 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum746 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146870) =
      [(79161, 2), (79162, 2), (79163, 2)])

/-- Fully split scalar CSR row 146871, above 1009807. -/
theorem row_146871 : ordinaryPi (FullData.A.row (146871 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1009807) := ⟨Elkies28.K28Z031.datum747.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146871 : Fin 149155) 1009807
    Elkies28.K28Z031.datum747.translatedRoot Elkies28.K28Z031.datum748.translatedRoot Elkies28.K28Z031.datum749.translatedRoot
    Elkies28.K28Z031.datum747.exponent Elkies28.K28Z031.datum748.exponent Elkies28.K28Z031.datum749.exponent
    Elkies28.K28Z031.datum747.root Elkies28.K28Z031.datum748.root Elkies28.K28Z031.datum749.root
    79164 79165 79166
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum747 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum747 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum747 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum748 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum748 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum748 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum749 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum749 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum749 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79166, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146871) =
      [(79164, 2), (79165, 2), (79166, 2)])

/-- Fully split scalar CSR row 146872, above 1009873. -/
theorem row_146872 : ordinaryPi (FullData.A.row (146872 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1009873) := ⟨Elkies28.K28Z031.datum751.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146872 : Fin 149155) 1009873
    Elkies28.K28Z031.datum751.translatedRoot Elkies28.K28Z031.datum752.translatedRoot Elkies28.K28Z031.datum753.translatedRoot
    Elkies28.K28Z031.datum751.exponent Elkies28.K28Z031.datum752.exponent Elkies28.K28Z031.datum753.exponent
    Elkies28.K28Z031.datum751.root Elkies28.K28Z031.datum752.root Elkies28.K28Z031.datum753.root
    79168 79169 79170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum751 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum751 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum751 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum752 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum752 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum752 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum753 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum753 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum753 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146872) =
      [(79168, 2), (79169, 2), (79170, 2)])

/-- Fully split scalar CSR row 146873, above 1009963. -/
theorem row_146873 : ordinaryPi (FullData.A.row (146873 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1009963) := ⟨Elkies28.K28Z031.datum759.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146873 : Fin 149155) 1009963
    Elkies28.K28Z031.datum759.translatedRoot Elkies28.K28Z031.datum760.translatedRoot Elkies28.K28Z031.datum761.translatedRoot
    Elkies28.K28Z031.datum759.exponent Elkies28.K28Z031.datum760.exponent Elkies28.K28Z031.datum761.exponent
    Elkies28.K28Z031.datum759.root Elkies28.K28Z031.datum760.root Elkies28.K28Z031.datum761.root
    79176 79177 79178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum759 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum759 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum759 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum760 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum760 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum760 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum761 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum761 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum761 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146873) =
      [(79176, 2), (79177, 2), (79178, 2)])

/-- Fully split scalar CSR row 146874, above 1009997. -/
theorem row_146874 : ordinaryPi (FullData.A.row (146874 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1009997) := ⟨Elkies28.K28Z031.datum764.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146874 : Fin 149155) 1009997
    Elkies28.K28Z031.datum764.translatedRoot Elkies28.K28Z031.datum765.translatedRoot Elkies28.K28Z031.datum766.translatedRoot
    Elkies28.K28Z031.datum764.exponent Elkies28.K28Z031.datum765.exponent Elkies28.K28Z031.datum766.exponent
    Elkies28.K28Z031.datum764.root Elkies28.K28Z031.datum765.root Elkies28.K28Z031.datum766.root
    79181 79182 79183
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum764 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum764 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum764 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum765 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum765 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum765 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum766 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum766 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum766 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79183, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146874) =
      [(79181, 2), (79182, 2), (79183, 2)])

/-- Fully split scalar CSR row 146875, above 1010083. -/
theorem row_146875 : ordinaryPi (FullData.A.row (146875 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1010083) := ⟨Elkies28.K28Z031.datum770.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146875 : Fin 149155) 1010083
    Elkies28.K28Z031.datum770.translatedRoot Elkies28.K28Z031.datum771.translatedRoot Elkies28.K28Z031.datum772.translatedRoot
    Elkies28.K28Z031.datum770.exponent Elkies28.K28Z031.datum771.exponent Elkies28.K28Z031.datum772.exponent
    Elkies28.K28Z031.datum770.root Elkies28.K28Z031.datum771.root Elkies28.K28Z031.datum772.root
    79187 79188 79189
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum770 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum770 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum770 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum771 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum771 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum771 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum772 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum772 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum772 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79189, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146875) =
      [(79187, 2), (79188, 2), (79189, 2)])

/-- Fully split scalar CSR row 146876, above 1010167. -/
theorem row_146876 : ordinaryPi (FullData.A.row (146876 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1010167) := ⟨Elkies28.K28Z031.datum774.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146876 : Fin 149155) 1010167
    Elkies28.K28Z031.datum774.translatedRoot Elkies28.K28Z031.datum775.translatedRoot Elkies28.K28Z031.datum776.translatedRoot
    Elkies28.K28Z031.datum774.exponent Elkies28.K28Z031.datum775.exponent Elkies28.K28Z031.datum776.exponent
    Elkies28.K28Z031.datum774.root Elkies28.K28Z031.datum775.root Elkies28.K28Z031.datum776.root
    79191 79192 79193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum774 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum774 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum774 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum775 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum775 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum775 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum776 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum776 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum776 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146876) =
      [(79191, 2), (79192, 2), (79193, 2)])

/-- Fully split scalar CSR row 146877, above 1010179. -/
theorem row_146877 : ordinaryPi (FullData.A.row (146877 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1010179) := ⟨Elkies28.K28Z031.datum777.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146877 : Fin 149155) 1010179
    Elkies28.K28Z031.datum777.translatedRoot Elkies28.K28Z031.datum778.translatedRoot Elkies28.K28Z031.datum779.translatedRoot
    Elkies28.K28Z031.datum777.exponent Elkies28.K28Z031.datum778.exponent Elkies28.K28Z031.datum779.exponent
    Elkies28.K28Z031.datum777.root Elkies28.K28Z031.datum778.root Elkies28.K28Z031.datum779.root
    79194 79195 79196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum777 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum777 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum777 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum778 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum778 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum778 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum779 ∈ Elkies28.K28C395.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum779 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum779 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146877) =
      [(79194, 2), (79195, 2), (79196, 2)])

/-- Fully split scalar CSR row 146878, above 1010461. -/
theorem row_146878 : ordinaryPi (FullData.A.row (146878 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1010461) := ⟨Elkies28.K28Z031.datum791.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146878 : Fin 149155) 1010461
    Elkies28.K28Z031.datum791.translatedRoot Elkies28.K28Z031.datum792.translatedRoot Elkies28.K28Z031.datum793.translatedRoot
    Elkies28.K28Z031.datum791.exponent Elkies28.K28Z031.datum792.exponent Elkies28.K28Z031.datum793.exponent
    Elkies28.K28Z031.datum791.root Elkies28.K28Z031.datum792.root Elkies28.K28Z031.datum793.root
    79208 79209 79210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum791 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum791 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum791 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum792 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum792 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum792 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum793 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum793 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum793 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146878) =
      [(79208, 2), (79209, 2), (79210, 2)])

/-- Fully split scalar CSR row 146879, above 1010467. -/
theorem row_146879 : ordinaryPi (FullData.A.row (146879 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1010467) := ⟨Elkies28.K28Z031.datum794.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146879 : Fin 149155) 1010467
    Elkies28.K28Z031.datum794.translatedRoot Elkies28.K28Z031.datum795.translatedRoot Elkies28.K28Z031.datum796.translatedRoot
    Elkies28.K28Z031.datum794.exponent Elkies28.K28Z031.datum795.exponent Elkies28.K28Z031.datum796.exponent
    Elkies28.K28Z031.datum794.root Elkies28.K28Z031.datum795.root Elkies28.K28Z031.datum796.root
    79211 79212 79213
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum794 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum794 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum794 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum795 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum795 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum795 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum796 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum796 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum796 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79213, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146879) =
      [(79211, 2), (79212, 2), (79213, 2)])

/-- Fully split scalar CSR row 146880, above 1010519. -/
theorem row_146880 : ordinaryPi (FullData.A.row (146880 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1010519) := ⟨Elkies28.K28Z031.datum798.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146880 : Fin 149155) 1010519
    Elkies28.K28Z031.datum798.translatedRoot Elkies28.K28Z031.datum799.translatedRoot Elkies28.K28Z031.datum800.translatedRoot
    Elkies28.K28Z031.datum798.exponent Elkies28.K28Z031.datum799.exponent Elkies28.K28Z031.datum800.exponent
    Elkies28.K28Z031.datum798.root Elkies28.K28Z031.datum799.root Elkies28.K28Z031.datum800.root
    79215 79216 79217
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum798 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum798 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum798 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum799 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum799 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum799 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum800 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum800 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum800 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79217, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146880) =
      [(79215, 2), (79216, 2), (79217, 2)])

/-- Fully split scalar CSR row 146881, above 1010579. -/
theorem row_146881 : ordinaryPi (FullData.A.row (146881 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1010579) := ⟨Elkies28.K28Z031.datum801.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146881 : Fin 149155) 1010579
    Elkies28.K28Z031.datum801.translatedRoot Elkies28.K28Z031.datum802.translatedRoot Elkies28.K28Z031.datum803.translatedRoot
    Elkies28.K28Z031.datum801.exponent Elkies28.K28Z031.datum802.exponent Elkies28.K28Z031.datum803.exponent
    Elkies28.K28Z031.datum801.root Elkies28.K28Z031.datum802.root Elkies28.K28Z031.datum803.root
    79218 79219 79220
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum801 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum801 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum801 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum802 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum802 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum802 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum803 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum803 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum803 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79220, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146881) =
      [(79218, 2), (79219, 2), (79220, 2)])

/-- Fully split scalar CSR row 146882, above 1010687. -/
theorem row_146882 : ordinaryPi (FullData.A.row (146882 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1010687) := ⟨Elkies28.K28Z031.datum809.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146882 : Fin 149155) 1010687
    Elkies28.K28Z031.datum809.translatedRoot Elkies28.K28Z031.datum810.translatedRoot Elkies28.K28Z031.datum811.translatedRoot
    Elkies28.K28Z031.datum809.exponent Elkies28.K28Z031.datum810.exponent Elkies28.K28Z031.datum811.exponent
    Elkies28.K28Z031.datum809.root Elkies28.K28Z031.datum810.root Elkies28.K28Z031.datum811.root
    79226 79227 79228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum809 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum809 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum809 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum810 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum810 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum810 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum811 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum811 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum811 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146882) =
      [(79226, 2), (79227, 2), (79228, 2)])

/-- Fully split scalar CSR row 146883, above 1010897. -/
theorem row_146883 : ordinaryPi (FullData.A.row (146883 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1010897) := ⟨Elkies28.K28Z031.datum823.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146883 : Fin 149155) 1010897
    Elkies28.K28Z031.datum823.translatedRoot Elkies28.K28Z031.datum824.translatedRoot Elkies28.K28Z031.datum825.translatedRoot
    Elkies28.K28Z031.datum823.exponent Elkies28.K28Z031.datum824.exponent Elkies28.K28Z031.datum825.exponent
    Elkies28.K28Z031.datum823.root Elkies28.K28Z031.datum824.root Elkies28.K28Z031.datum825.root
    79240 79241 79242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum823 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum823 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum823 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum824 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum824 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum824 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum825 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum825 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum825 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146883) =
      [(79240, 2), (79241, 2), (79242, 2)])

/-- Fully split scalar CSR row 146884, above 1010899. -/
theorem row_146884 : ordinaryPi (FullData.A.row (146884 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1010899) := ⟨Elkies28.K28Z031.datum826.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146884 : Fin 149155) 1010899
    Elkies28.K28Z031.datum826.translatedRoot Elkies28.K28Z031.datum827.translatedRoot Elkies28.K28Z031.datum828.translatedRoot
    Elkies28.K28Z031.datum826.exponent Elkies28.K28Z031.datum827.exponent Elkies28.K28Z031.datum828.exponent
    Elkies28.K28Z031.datum826.root Elkies28.K28Z031.datum827.root Elkies28.K28Z031.datum828.root
    79243 79244 79245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum826 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum826 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum826 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum827 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum827 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum827 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum828 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum828 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum828 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146884) =
      [(79243, 2), (79244, 2), (79245, 2)])

/-- Fully split scalar CSR row 146885, above 1011079. -/
theorem row_146885 : ordinaryPi (FullData.A.row (146885 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1011079) := ⟨Elkies28.K28Z031.datum835.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146885 : Fin 149155) 1011079
    Elkies28.K28Z031.datum835.translatedRoot Elkies28.K28Z031.datum836.translatedRoot Elkies28.K28Z031.datum837.translatedRoot
    Elkies28.K28Z031.datum835.exponent Elkies28.K28Z031.datum836.exponent Elkies28.K28Z031.datum837.exponent
    Elkies28.K28Z031.datum835.root Elkies28.K28Z031.datum836.root Elkies28.K28Z031.datum837.root
    79252 79253 79254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum835 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum835 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum835 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum836 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum836 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum836 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum837 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum837 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum837 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146885) =
      [(79252, 2), (79253, 2), (79254, 2)])

/-- Fully split scalar CSR row 146886, above 1011217. -/
theorem row_146886 : ordinaryPi (FullData.A.row (146886 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1011217) := ⟨Elkies28.K28Z031.datum844.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146886 : Fin 149155) 1011217
    Elkies28.K28Z031.datum844.translatedRoot Elkies28.K28Z031.datum845.translatedRoot Elkies28.K28Z031.datum846.translatedRoot
    Elkies28.K28Z031.datum844.exponent Elkies28.K28Z031.datum845.exponent Elkies28.K28Z031.datum846.exponent
    Elkies28.K28Z031.datum844.root Elkies28.K28Z031.datum845.root Elkies28.K28Z031.datum846.root
    79261 79262 79263
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum844 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum844 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum844 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum845 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum845 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum845 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum846 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum846 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum846 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79263, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146886) =
      [(79261, 2), (79262, 2), (79263, 2)])

/-- Fully split scalar CSR row 146887, above 1011271. -/
theorem row_146887 : ordinaryPi (FullData.A.row (146887 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1011271) := ⟨Elkies28.K28Z031.datum849.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146887 : Fin 149155) 1011271
    Elkies28.K28Z031.datum849.translatedRoot Elkies28.K28Z031.datum850.translatedRoot Elkies28.K28Z031.datum851.translatedRoot
    Elkies28.K28Z031.datum849.exponent Elkies28.K28Z031.datum850.exponent Elkies28.K28Z031.datum851.exponent
    Elkies28.K28Z031.datum849.root Elkies28.K28Z031.datum850.root Elkies28.K28Z031.datum851.root
    79266 79267 79268
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum849 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum849 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum849 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum850 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum850 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum850 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum851 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum851 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum851 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79268, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146887) =
      [(79266, 2), (79267, 2), (79268, 2)])

/-- Fully split scalar CSR row 146888, above 1011289. -/
theorem row_146888 : ordinaryPi (FullData.A.row (146888 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1011289) := ⟨Elkies28.K28Z031.datum854.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146888 : Fin 149155) 1011289
    Elkies28.K28Z031.datum854.translatedRoot Elkies28.K28Z031.datum855.translatedRoot Elkies28.K28Z031.datum856.translatedRoot
    Elkies28.K28Z031.datum854.exponent Elkies28.K28Z031.datum855.exponent Elkies28.K28Z031.datum856.exponent
    Elkies28.K28Z031.datum854.root Elkies28.K28Z031.datum855.root Elkies28.K28Z031.datum856.root
    79271 79272 79273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum854 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum854 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum854 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum855 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum855 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum855 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum856 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum856 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum856 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146888) =
      [(79271, 2), (79272, 2), (79273, 2)])

/-- Fully split scalar CSR row 146889, above 1011583. -/
theorem row_146889 : ordinaryPi (FullData.A.row (146889 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1011583) := ⟨Elkies28.K28Z031.datum868.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146889 : Fin 149155) 1011583
    Elkies28.K28Z031.datum868.translatedRoot Elkies28.K28Z031.datum869.translatedRoot Elkies28.K28Z031.datum870.translatedRoot
    Elkies28.K28Z031.datum868.exponent Elkies28.K28Z031.datum869.exponent Elkies28.K28Z031.datum870.exponent
    Elkies28.K28Z031.datum868.root Elkies28.K28Z031.datum869.root Elkies28.K28Z031.datum870.root
    79285 79286 79287
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum868 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum868 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum868 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum869 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum869 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum869 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum870 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum870 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum870 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79287, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146889) =
      [(79285, 2), (79286, 2), (79287, 2)])

/-- Fully split scalar CSR row 146890, above 1011599. -/
theorem row_146890 : ordinaryPi (FullData.A.row (146890 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1011599) := ⟨Elkies28.K28Z031.datum873.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146890 : Fin 149155) 1011599
    Elkies28.K28Z031.datum873.translatedRoot Elkies28.K28Z031.datum874.translatedRoot Elkies28.K28Z031.datum875.translatedRoot
    Elkies28.K28Z031.datum873.exponent Elkies28.K28Z031.datum874.exponent Elkies28.K28Z031.datum875.exponent
    Elkies28.K28Z031.datum873.root Elkies28.K28Z031.datum874.root Elkies28.K28Z031.datum875.root
    79290 79291 79292
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum873 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum873 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum873 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum874 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum874 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum874 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum875 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum875 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum875 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79292, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146890) =
      [(79290, 2), (79291, 2), (79292, 2)])

/-- Fully split scalar CSR row 146891, above 1011733. -/
theorem row_146891 : ordinaryPi (FullData.A.row (146891 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1011733) := ⟨Elkies28.K28Z031.datum881.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146891 : Fin 149155) 1011733
    Elkies28.K28Z031.datum881.translatedRoot Elkies28.K28Z031.datum882.translatedRoot Elkies28.K28Z031.datum883.translatedRoot
    Elkies28.K28Z031.datum881.exponent Elkies28.K28Z031.datum882.exponent Elkies28.K28Z031.datum883.exponent
    Elkies28.K28Z031.datum881.root Elkies28.K28Z031.datum882.root Elkies28.K28Z031.datum883.root
    79298 79299 79300
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum881 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum881 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum881 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum882 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum882 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum882 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum883 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum883 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum883 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79300, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146891) =
      [(79298, 2), (79299, 2), (79300, 2)])

/-- Fully split scalar CSR row 146892, above 1011779. -/
theorem row_146892 : ordinaryPi (FullData.A.row (146892 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1011779) := ⟨Elkies28.K28Z031.datum886.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146892 : Fin 149155) 1011779
    Elkies28.K28Z031.datum886.translatedRoot Elkies28.K28Z031.datum887.translatedRoot Elkies28.K28Z031.datum888.translatedRoot
    Elkies28.K28Z031.datum886.exponent Elkies28.K28Z031.datum887.exponent Elkies28.K28Z031.datum888.exponent
    Elkies28.K28Z031.datum886.root Elkies28.K28Z031.datum887.root Elkies28.K28Z031.datum888.root
    79303 79304 79305
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum886 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum886 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum886 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum887 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum887 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum887 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum888 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum888 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum888 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79305, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146892) =
      [(79303, 2), (79304, 2), (79305, 2)])

/-- Fully split scalar CSR row 146893, above 1011889. -/
theorem row_146893 : ordinaryPi (FullData.A.row (146893 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1011889) := ⟨Elkies28.K28Z031.datum892.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146893 : Fin 149155) 1011889
    Elkies28.K28Z031.datum892.translatedRoot Elkies28.K28Z031.datum893.translatedRoot Elkies28.K28Z031.datum894.translatedRoot
    Elkies28.K28Z031.datum892.exponent Elkies28.K28Z031.datum893.exponent Elkies28.K28Z031.datum894.exponent
    Elkies28.K28Z031.datum892.root Elkies28.K28Z031.datum893.root Elkies28.K28Z031.datum894.root
    79309 79310 79311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum892 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum892 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum892 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum893 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum893 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum893 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum894 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum894 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum894 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146893) =
      [(79309, 2), (79310, 2), (79311, 2)])

/-- Fully split scalar CSR row 146894, above 1011947. -/
theorem row_146894 : ordinaryPi (FullData.A.row (146894 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1011947) := ⟨Elkies28.K28Z031.datum897.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146894 : Fin 149155) 1011947
    Elkies28.K28Z031.datum897.translatedRoot Elkies28.K28Z031.datum898.translatedRoot Elkies28.K28Z031.datum899.translatedRoot
    Elkies28.K28Z031.datum897.exponent Elkies28.K28Z031.datum898.exponent Elkies28.K28Z031.datum899.exponent
    Elkies28.K28Z031.datum897.root Elkies28.K28Z031.datum898.root Elkies28.K28Z031.datum899.root
    79314 79315 79316
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum897 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum897 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum897 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum898 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum898 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum898 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum899 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum899 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum899 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79316, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146894) =
      [(79314, 2), (79315, 2), (79316, 2)])

/-- Fully split scalar CSR row 146895, above 1012009. -/
theorem row_146895 : ordinaryPi (FullData.A.row (146895 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1012009) := ⟨Elkies28.K28Z031.datum904.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146895 : Fin 149155) 1012009
    Elkies28.K28Z031.datum904.translatedRoot Elkies28.K28Z031.datum905.translatedRoot Elkies28.K28Z031.datum906.translatedRoot
    Elkies28.K28Z031.datum904.exponent Elkies28.K28Z031.datum905.exponent Elkies28.K28Z031.datum906.exponent
    Elkies28.K28Z031.datum904.root Elkies28.K28Z031.datum905.root Elkies28.K28Z031.datum906.root
    79321 79322 79323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum904 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum904 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum904 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum905 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum905 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum905 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum906 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum906 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum906 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146895) =
      [(79321, 2), (79322, 2), (79323, 2)])

/-- Fully split scalar CSR row 146896, above 1012189. -/
theorem row_146896 : ordinaryPi (FullData.A.row (146896 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1012189) := ⟨Elkies28.K28Z031.datum912.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146896 : Fin 149155) 1012189
    Elkies28.K28Z031.datum912.translatedRoot Elkies28.K28Z031.datum913.translatedRoot Elkies28.K28Z031.datum914.translatedRoot
    Elkies28.K28Z031.datum912.exponent Elkies28.K28Z031.datum913.exponent Elkies28.K28Z031.datum914.exponent
    Elkies28.K28Z031.datum912.root Elkies28.K28Z031.datum913.root Elkies28.K28Z031.datum914.root
    79329 79330 79331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum912 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum912 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum912 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum913 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum913 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum913 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum914 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum914 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum914 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146896) =
      [(79329, 2), (79330, 2), (79331, 2)])

/-- Fully split scalar CSR row 146897, above 1012229. -/
theorem row_146897 : ordinaryPi (FullData.A.row (146897 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1012229) := ⟨Elkies28.K28Z031.datum917.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146897 : Fin 149155) 1012229
    Elkies28.K28Z031.datum917.translatedRoot Elkies28.K28Z031.datum918.translatedRoot Elkies28.K28Z031.datum919.translatedRoot
    Elkies28.K28Z031.datum917.exponent Elkies28.K28Z031.datum918.exponent Elkies28.K28Z031.datum919.exponent
    Elkies28.K28Z031.datum917.root Elkies28.K28Z031.datum918.root Elkies28.K28Z031.datum919.root
    79334 79335 79336
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum917 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum917 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum917 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum918 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum918 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum918 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum919 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum919 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum919 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79336, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146897) =
      [(79334, 2), (79335, 2), (79336, 2)])

/-- Fully split scalar CSR row 146898, above 1012259. -/
theorem row_146898 : ordinaryPi (FullData.A.row (146898 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1012259) := ⟨Elkies28.K28Z031.datum921.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146898 : Fin 149155) 1012259
    Elkies28.K28Z031.datum921.translatedRoot Elkies28.K28Z031.datum922.translatedRoot Elkies28.K28Z031.datum923.translatedRoot
    Elkies28.K28Z031.datum921.exponent Elkies28.K28Z031.datum922.exponent Elkies28.K28Z031.datum923.exponent
    Elkies28.K28Z031.datum921.root Elkies28.K28Z031.datum922.root Elkies28.K28Z031.datum923.root
    79338 79339 79340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum921 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum921 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum921 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum922 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum922 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum922 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum923 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum923 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum923 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146898) =
      [(79338, 2), (79339, 2), (79340, 2)])

/-- Fully split scalar CSR row 146899, above 1012267. -/
theorem row_146899 : ordinaryPi (FullData.A.row (146899 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1012267) := ⟨Elkies28.K28Z031.datum924.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146899 : Fin 149155) 1012267
    Elkies28.K28Z031.datum924.translatedRoot Elkies28.K28Z031.datum925.translatedRoot Elkies28.K28Z031.datum926.translatedRoot
    Elkies28.K28Z031.datum924.exponent Elkies28.K28Z031.datum925.exponent Elkies28.K28Z031.datum926.exponent
    Elkies28.K28Z031.datum924.root Elkies28.K28Z031.datum925.root Elkies28.K28Z031.datum926.root
    79341 79342 79343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum924 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum924 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum924 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum925 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum925 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum925 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum926 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum926 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum926 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146899) =
      [(79341, 2), (79342, 2), (79343, 2)])

/-- Fully split scalar CSR row 146900, above 1012307. -/
theorem row_146900 : ordinaryPi (FullData.A.row (146900 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1012307) := ⟨Elkies28.K28Z031.datum928.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146900 : Fin 149155) 1012307
    Elkies28.K28Z031.datum928.translatedRoot Elkies28.K28Z031.datum929.translatedRoot Elkies28.K28Z031.datum930.translatedRoot
    Elkies28.K28Z031.datum928.exponent Elkies28.K28Z031.datum929.exponent Elkies28.K28Z031.datum930.exponent
    Elkies28.K28Z031.datum928.root Elkies28.K28Z031.datum929.root Elkies28.K28Z031.datum930.root
    79345 79346 79347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum928 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum928 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum928 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum929 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum929 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum929 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum930 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum930 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum930 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146900) =
      [(79345, 2), (79346, 2), (79347, 2)])

/-- Fully split scalar CSR row 146901, above 1012369. -/
theorem row_146901 : ordinaryPi (FullData.A.row (146901 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1012369) := ⟨Elkies28.K28Z031.datum931.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146901 : Fin 149155) 1012369
    Elkies28.K28Z031.datum931.translatedRoot Elkies28.K28Z031.datum932.translatedRoot Elkies28.K28Z031.datum933.translatedRoot
    Elkies28.K28Z031.datum931.exponent Elkies28.K28Z031.datum932.exponent Elkies28.K28Z031.datum933.exponent
    Elkies28.K28Z031.datum931.root Elkies28.K28Z031.datum932.root Elkies28.K28Z031.datum933.root
    79348 79349 79350
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum931 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum931 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum931 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum932 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum932 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum932 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum933 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum933 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum933 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79350, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146901) =
      [(79348, 2), (79349, 2), (79350, 2)])

/-- Fully split scalar CSR row 146902, above 1012717. -/
theorem row_146902 : ordinaryPi (FullData.A.row (146902 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1012717) := ⟨Elkies28.K28Z031.datum954.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146902 : Fin 149155) 1012717
    Elkies28.K28Z031.datum954.translatedRoot Elkies28.K28Z031.datum955.translatedRoot Elkies28.K28Z031.datum956.translatedRoot
    Elkies28.K28Z031.datum954.exponent Elkies28.K28Z031.datum955.exponent Elkies28.K28Z031.datum956.exponent
    Elkies28.K28Z031.datum954.root Elkies28.K28Z031.datum955.root Elkies28.K28Z031.datum956.root
    79371 79372 79373
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum954 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum954 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum954 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum955 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum955 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum955 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum956 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum956 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum956 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79373, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146902) =
      [(79371, 2), (79372, 2), (79373, 2)])

/-- Fully split scalar CSR row 146903, above 1012733. -/
theorem row_146903 : ordinaryPi (FullData.A.row (146903 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1012733) := ⟨Elkies28.K28Z031.datum958.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146903 : Fin 149155) 1012733
    Elkies28.K28Z031.datum958.translatedRoot Elkies28.K28Z031.datum959.translatedRoot Elkies28.K28Z031.datum960.translatedRoot
    Elkies28.K28Z031.datum958.exponent Elkies28.K28Z031.datum959.exponent Elkies28.K28Z031.datum960.exponent
    Elkies28.K28Z031.datum958.root Elkies28.K28Z031.datum959.root Elkies28.K28Z031.datum960.root
    79375 79376 79377
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum958 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum958 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum958 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum959 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum959 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum959 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum960 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum960 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum960 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79377, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146903) =
      [(79375, 2), (79376, 2), (79377, 2)])

/-- Fully split scalar CSR row 146904, above 1012811. -/
theorem row_146904 : ordinaryPi (FullData.A.row (146904 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1012811) := ⟨Elkies28.K28Z031.datum963.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146904 : Fin 149155) 1012811
    Elkies28.K28Z031.datum963.translatedRoot Elkies28.K28Z031.datum964.translatedRoot Elkies28.K28Z031.datum965.translatedRoot
    Elkies28.K28Z031.datum963.exponent Elkies28.K28Z031.datum964.exponent Elkies28.K28Z031.datum965.exponent
    Elkies28.K28Z031.datum963.root Elkies28.K28Z031.datum964.root Elkies28.K28Z031.datum965.root
    79380 79381 79382
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum963 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum963 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum963 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum964 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum964 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum964 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum965 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum965 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum965 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79382, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146904) =
      [(79380, 2), (79381, 2), (79382, 2)])

/-- Fully split scalar CSR row 146905, above 1012919. -/
theorem row_146905 : ordinaryPi (FullData.A.row (146905 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1012919) := ⟨Elkies28.K28Z031.datum968.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146905 : Fin 149155) 1012919
    Elkies28.K28Z031.datum968.translatedRoot Elkies28.K28Z031.datum969.translatedRoot Elkies28.K28Z031.datum970.translatedRoot
    Elkies28.K28Z031.datum968.exponent Elkies28.K28Z031.datum969.exponent Elkies28.K28Z031.datum970.exponent
    Elkies28.K28Z031.datum968.root Elkies28.K28Z031.datum969.root Elkies28.K28Z031.datum970.root
    79385 79386 79387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum968 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum968 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum968 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum969 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum969 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum969 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum970 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum970 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum970 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146905) =
      [(79385, 2), (79386, 2), (79387, 2)])

/-- Fully split scalar CSR row 146906, above 1012981. -/
theorem row_146906 : ordinaryPi (FullData.A.row (146906 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1012981) := ⟨Elkies28.K28Z031.datum972.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146906 : Fin 149155) 1012981
    Elkies28.K28Z031.datum972.translatedRoot Elkies28.K28Z031.datum973.translatedRoot Elkies28.K28Z031.datum974.translatedRoot
    Elkies28.K28Z031.datum972.exponent Elkies28.K28Z031.datum973.exponent Elkies28.K28Z031.datum974.exponent
    Elkies28.K28Z031.datum972.root Elkies28.K28Z031.datum973.root Elkies28.K28Z031.datum974.root
    79389 79390 79391
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum972 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum972 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum972 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum973 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum973 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum973 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum974 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum974 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum974 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79391, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146906) =
      [(79389, 2), (79390, 2), (79391, 2)])

/-- Fully split scalar CSR row 146907, above 1013063. -/
theorem row_146907 : ordinaryPi (FullData.A.row (146907 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1013063) := ⟨Elkies28.K28Z031.datum979.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146907 : Fin 149155) 1013063
    Elkies28.K28Z031.datum979.translatedRoot Elkies28.K28Z031.datum980.translatedRoot Elkies28.K28Z031.datum981.translatedRoot
    Elkies28.K28Z031.datum979.exponent Elkies28.K28Z031.datum980.exponent Elkies28.K28Z031.datum981.exponent
    Elkies28.K28Z031.datum979.root Elkies28.K28Z031.datum980.root Elkies28.K28Z031.datum981.root
    79396 79397 79398
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum979 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum979 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum979 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum980 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum980 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum980 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum981 ∈ Elkies28.K28C396.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum981 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum981 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79398, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146907) =
      [(79396, 2), (79397, 2), (79398, 2)])

/-- Fully split scalar CSR row 146908, above 1013291. -/
theorem row_146908 : ordinaryPi (FullData.A.row (146908 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1013291) := ⟨Elkies28.K28Z031.datum985.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146908 : Fin 149155) 1013291
    Elkies28.K28Z031.datum985.translatedRoot Elkies28.K28Z031.datum986.translatedRoot Elkies28.K28Z031.datum987.translatedRoot
    Elkies28.K28Z031.datum985.exponent Elkies28.K28Z031.datum986.exponent Elkies28.K28Z031.datum987.exponent
    Elkies28.K28Z031.datum985.root Elkies28.K28Z031.datum986.root Elkies28.K28Z031.datum987.root
    79402 79403 79404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum985 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum985 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum985 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum986 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum986 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum986 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum987 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum987 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum987 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146908) =
      [(79402, 2), (79403, 2), (79404, 2)])

/-- Fully split scalar CSR row 146909, above 1013377. -/
theorem row_146909 : ordinaryPi (FullData.A.row (146909 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1013377) := ⟨Elkies28.K28Z031.datum988.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146909 : Fin 149155) 1013377
    Elkies28.K28Z031.datum988.translatedRoot Elkies28.K28Z031.datum989.translatedRoot Elkies28.K28Z031.datum990.translatedRoot
    Elkies28.K28Z031.datum988.exponent Elkies28.K28Z031.datum989.exponent Elkies28.K28Z031.datum990.exponent
    Elkies28.K28Z031.datum988.root Elkies28.K28Z031.datum989.root Elkies28.K28Z031.datum990.root
    79405 79406 79407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum988 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum988 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum988 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum989 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum989 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum989 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum990 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum990 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum990 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146909) =
      [(79405, 2), (79406, 2), (79407, 2)])

/-- Fully split scalar CSR row 146910, above 1013563. -/
theorem row_146910 : ordinaryPi (FullData.A.row (146910 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1013563) := ⟨Elkies28.K28Z031.datum998.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146910 : Fin 149155) 1013563
    Elkies28.K28Z031.datum998.translatedRoot Elkies28.K28Z031.datum999.translatedRoot Elkies28.K28Z032.datum000.translatedRoot
    Elkies28.K28Z031.datum998.exponent Elkies28.K28Z031.datum999.exponent Elkies28.K28Z032.datum000.exponent
    Elkies28.K28Z031.datum998.root Elkies28.K28Z031.datum999.root Elkies28.K28Z032.datum000.root
    79415 79416 79417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum998 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum998 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum998 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum999 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum999 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum999 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum000 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum000 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum000 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146910) =
      [(79415, 2), (79416, 2), (79417, 2)])

/-- Fully split scalar CSR row 146911, above 1013699. -/
theorem row_146911 : ordinaryPi (FullData.A.row (146911 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1013699) := ⟨Elkies28.K28Z032.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146911 : Fin 149155) 1013699
    Elkies28.K28Z032.datum008.translatedRoot Elkies28.K28Z032.datum009.translatedRoot Elkies28.K28Z032.datum010.translatedRoot
    Elkies28.K28Z032.datum008.exponent Elkies28.K28Z032.datum009.exponent Elkies28.K28Z032.datum010.exponent
    Elkies28.K28Z032.datum008.root Elkies28.K28Z032.datum009.root Elkies28.K28Z032.datum010.root
    79425 79426 79427
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum008 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum008 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum008 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum009 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum009 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum009 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum010 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum010 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum010 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79427, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146911) =
      [(79425, 2), (79426, 2), (79427, 2)])

/-- Fully split scalar CSR row 146912, above 1013711. -/
theorem row_146912 : ordinaryPi (FullData.A.row (146912 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1013711) := ⟨Elkies28.K28Z032.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146912 : Fin 149155) 1013711
    Elkies28.K28Z032.datum011.translatedRoot Elkies28.K28Z032.datum012.translatedRoot Elkies28.K28Z032.datum013.translatedRoot
    Elkies28.K28Z032.datum011.exponent Elkies28.K28Z032.datum012.exponent Elkies28.K28Z032.datum013.exponent
    Elkies28.K28Z032.datum011.root Elkies28.K28Z032.datum012.root Elkies28.K28Z032.datum013.root
    79428 79429 79430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum011 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum011 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum011 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum012 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum012 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum012 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum013 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum013 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum013 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146912) =
      [(79428, 2), (79429, 2), (79430, 2)])

/-- Fully split scalar CSR row 146913, above 1013717. -/
theorem row_146913 : ordinaryPi (FullData.A.row (146913 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1013717) := ⟨Elkies28.K28Z032.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146913 : Fin 149155) 1013717
    Elkies28.K28Z032.datum015.translatedRoot Elkies28.K28Z032.datum016.translatedRoot Elkies28.K28Z032.datum017.translatedRoot
    Elkies28.K28Z032.datum015.exponent Elkies28.K28Z032.datum016.exponent Elkies28.K28Z032.datum017.exponent
    Elkies28.K28Z032.datum015.root Elkies28.K28Z032.datum016.root Elkies28.K28Z032.datum017.root
    79432 79433 79434
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum015 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum015 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum015 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum016 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum016 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum016 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum017 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum017 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum017 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79434, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146913) =
      [(79432, 2), (79433, 2), (79434, 2)])

/-- Fully split scalar CSR row 146914, above 1013729. -/
theorem row_146914 : ordinaryPi (FullData.A.row (146914 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1013729) := ⟨Elkies28.K28Z032.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146914 : Fin 149155) 1013729
    Elkies28.K28Z032.datum018.translatedRoot Elkies28.K28Z032.datum019.translatedRoot Elkies28.K28Z032.datum020.translatedRoot
    Elkies28.K28Z032.datum018.exponent Elkies28.K28Z032.datum019.exponent Elkies28.K28Z032.datum020.exponent
    Elkies28.K28Z032.datum018.root Elkies28.K28Z032.datum019.root Elkies28.K28Z032.datum020.root
    79435 79436 79437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum018 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum018 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum018 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum019 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum019 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum019 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum020 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum020 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum020 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146914) =
      [(79435, 2), (79436, 2), (79437, 2)])

/-- Fully split scalar CSR row 146915, above 1013839. -/
theorem row_146915 : ordinaryPi (FullData.A.row (146915 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1013839) := ⟨Elkies28.K28Z032.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146915 : Fin 149155) 1013839
    Elkies28.K28Z032.datum023.translatedRoot Elkies28.K28Z032.datum024.translatedRoot Elkies28.K28Z032.datum025.translatedRoot
    Elkies28.K28Z032.datum023.exponent Elkies28.K28Z032.datum024.exponent Elkies28.K28Z032.datum025.exponent
    Elkies28.K28Z032.datum023.root Elkies28.K28Z032.datum024.root Elkies28.K28Z032.datum025.root
    79440 79441 79442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum023 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum023 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum023 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum024 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum024 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum024 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum025 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum025 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum025 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146915) =
      [(79440, 2), (79441, 2), (79442, 2)])

/-- Fully split scalar CSR row 146916, above 1013893. -/
theorem row_146916 : ordinaryPi (FullData.A.row (146916 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1013893) := ⟨Elkies28.K28Z032.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146916 : Fin 149155) 1013893
    Elkies28.K28Z032.datum029.translatedRoot Elkies28.K28Z032.datum030.translatedRoot Elkies28.K28Z032.datum031.translatedRoot
    Elkies28.K28Z032.datum029.exponent Elkies28.K28Z032.datum030.exponent Elkies28.K28Z032.datum031.exponent
    Elkies28.K28Z032.datum029.root Elkies28.K28Z032.datum030.root Elkies28.K28Z032.datum031.root
    79446 79447 79448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum029 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum029 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum029 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum030 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum030 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum030 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum031 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum031 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum031 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146916) =
      [(79446, 2), (79447, 2), (79448, 2)])

/-- Fully split scalar CSR row 146917, above 1014007. -/
theorem row_146917 : ordinaryPi (FullData.A.row (146917 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1014007) := ⟨Elkies28.K28Z032.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146917 : Fin 149155) 1014007
    Elkies28.K28Z032.datum036.translatedRoot Elkies28.K28Z032.datum037.translatedRoot Elkies28.K28Z032.datum038.translatedRoot
    Elkies28.K28Z032.datum036.exponent Elkies28.K28Z032.datum037.exponent Elkies28.K28Z032.datum038.exponent
    Elkies28.K28Z032.datum036.root Elkies28.K28Z032.datum037.root Elkies28.K28Z032.datum038.root
    79453 79454 79455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum036 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum036 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum036 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum037 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum037 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum037 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum038 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum038 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum038 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146917) =
      [(79453, 2), (79454, 2), (79455, 2)])

/-- Fully split scalar CSR row 146918, above 1014037. -/
theorem row_146918 : ordinaryPi (FullData.A.row (146918 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1014037) := ⟨Elkies28.K28Z032.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146918 : Fin 149155) 1014037
    Elkies28.K28Z032.datum040.translatedRoot Elkies28.K28Z032.datum041.translatedRoot Elkies28.K28Z032.datum042.translatedRoot
    Elkies28.K28Z032.datum040.exponent Elkies28.K28Z032.datum041.exponent Elkies28.K28Z032.datum042.exponent
    Elkies28.K28Z032.datum040.root Elkies28.K28Z032.datum041.root Elkies28.K28Z032.datum042.root
    79457 79458 79459
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum040 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum040 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum040 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum041 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum041 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum041 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum042 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum042 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum042 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79459, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146918) =
      [(79457, 2), (79458, 2), (79459, 2)])

/-- Fully split scalar CSR row 146919, above 1014113. -/
theorem row_146919 : ordinaryPi (FullData.A.row (146919 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1014113) := ⟨Elkies28.K28Z032.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146919 : Fin 149155) 1014113
    Elkies28.K28Z032.datum044.translatedRoot Elkies28.K28Z032.datum045.translatedRoot Elkies28.K28Z032.datum046.translatedRoot
    Elkies28.K28Z032.datum044.exponent Elkies28.K28Z032.datum045.exponent Elkies28.K28Z032.datum046.exponent
    Elkies28.K28Z032.datum044.root Elkies28.K28Z032.datum045.root Elkies28.K28Z032.datum046.root
    79461 79462 79463
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum044 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum044 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum044 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum045 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum045 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum045 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum046 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum046 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum046 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79463, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146919) =
      [(79461, 2), (79462, 2), (79463, 2)])

/-- Fully split scalar CSR row 146920, above 1014149. -/
theorem row_146920 : ordinaryPi (FullData.A.row (146920 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1014149) := ⟨Elkies28.K28Z032.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146920 : Fin 149155) 1014149
    Elkies28.K28Z032.datum049.translatedRoot Elkies28.K28Z032.datum050.translatedRoot Elkies28.K28Z032.datum051.translatedRoot
    Elkies28.K28Z032.datum049.exponent Elkies28.K28Z032.datum050.exponent Elkies28.K28Z032.datum051.exponent
    Elkies28.K28Z032.datum049.root Elkies28.K28Z032.datum050.root Elkies28.K28Z032.datum051.root
    79466 79467 79468
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum049 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum049 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum049 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum050 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum050 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum050 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum051 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum051 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum051 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79468, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146920) =
      [(79466, 2), (79467, 2), (79468, 2)])

/-- Fully split scalar CSR row 146921, above 1014287. -/
theorem row_146921 : ordinaryPi (FullData.A.row (146921 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1014287) := ⟨Elkies28.K28Z032.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146921 : Fin 149155) 1014287
    Elkies28.K28Z032.datum057.translatedRoot Elkies28.K28Z032.datum058.translatedRoot Elkies28.K28Z032.datum059.translatedRoot
    Elkies28.K28Z032.datum057.exponent Elkies28.K28Z032.datum058.exponent Elkies28.K28Z032.datum059.exponent
    Elkies28.K28Z032.datum057.root Elkies28.K28Z032.datum058.root Elkies28.K28Z032.datum059.root
    79474 79475 79476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum057 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum057 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum057 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum058 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum058 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum058 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum059 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum059 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum059 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146921) =
      [(79474, 2), (79475, 2), (79476, 2)])

/-- Fully split scalar CSR row 146922, above 1014317. -/
theorem row_146922 : ordinaryPi (FullData.A.row (146922 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1014317) := ⟨Elkies28.K28Z032.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146922 : Fin 149155) 1014317
    Elkies28.K28Z032.datum060.translatedRoot Elkies28.K28Z032.datum061.translatedRoot Elkies28.K28Z032.datum062.translatedRoot
    Elkies28.K28Z032.datum060.exponent Elkies28.K28Z032.datum061.exponent Elkies28.K28Z032.datum062.exponent
    Elkies28.K28Z032.datum060.root Elkies28.K28Z032.datum061.root Elkies28.K28Z032.datum062.root
    79477 79478 79479
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum060 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum060 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum060 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum061 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum061 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum061 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum062 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum062 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum062 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79479, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146922) =
      [(79477, 2), (79478, 2), (79479, 2)])

/-- Fully split scalar CSR row 146923, above 1014319. -/
theorem row_146923 : ordinaryPi (FullData.A.row (146923 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1014319) := ⟨Elkies28.K28Z032.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146923 : Fin 149155) 1014319
    Elkies28.K28Z032.datum063.translatedRoot Elkies28.K28Z032.datum064.translatedRoot Elkies28.K28Z032.datum065.translatedRoot
    Elkies28.K28Z032.datum063.exponent Elkies28.K28Z032.datum064.exponent Elkies28.K28Z032.datum065.exponent
    Elkies28.K28Z032.datum063.root Elkies28.K28Z032.datum064.root Elkies28.K28Z032.datum065.root
    79480 79481 79482
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum063 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum063 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum063 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum064 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum064 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum064 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum065 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum065 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum065 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79482, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146923) =
      [(79480, 2), (79481, 2), (79482, 2)])

/-- Fully split scalar CSR row 146924, above 1014539. -/
theorem row_146924 : ordinaryPi (FullData.A.row (146924 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1014539) := ⟨Elkies28.K28Z032.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146924 : Fin 149155) 1014539
    Elkies28.K28Z032.datum075.translatedRoot Elkies28.K28Z032.datum076.translatedRoot Elkies28.K28Z032.datum077.translatedRoot
    Elkies28.K28Z032.datum075.exponent Elkies28.K28Z032.datum076.exponent Elkies28.K28Z032.datum077.exponent
    Elkies28.K28Z032.datum075.root Elkies28.K28Z032.datum076.root Elkies28.K28Z032.datum077.root
    79492 79493 79494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum075 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum075 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum075 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum076 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum076 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum076 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum077 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum077 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum077 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146924) =
      [(79492, 2), (79493, 2), (79494, 2)])

/-- Fully split scalar CSR row 146925, above 1014547. -/
theorem row_146925 : ordinaryPi (FullData.A.row (146925 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1014547) := ⟨Elkies28.K28Z032.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146925 : Fin 149155) 1014547
    Elkies28.K28Z032.datum078.translatedRoot Elkies28.K28Z032.datum079.translatedRoot Elkies28.K28Z032.datum080.translatedRoot
    Elkies28.K28Z032.datum078.exponent Elkies28.K28Z032.datum079.exponent Elkies28.K28Z032.datum080.exponent
    Elkies28.K28Z032.datum078.root Elkies28.K28Z032.datum079.root Elkies28.K28Z032.datum080.root
    79495 79496 79497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum078 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum078 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum078 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum079 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum079 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum079 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum080 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum080 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum080 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146925) =
      [(79495, 2), (79496, 2), (79497, 2)])

/-- Fully split scalar CSR row 146926, above 1014571. -/
theorem row_146926 : ordinaryPi (FullData.A.row (146926 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1014571) := ⟨Elkies28.K28Z032.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146926 : Fin 149155) 1014571
    Elkies28.K28Z032.datum081.translatedRoot Elkies28.K28Z032.datum082.translatedRoot Elkies28.K28Z032.datum083.translatedRoot
    Elkies28.K28Z032.datum081.exponent Elkies28.K28Z032.datum082.exponent Elkies28.K28Z032.datum083.exponent
    Elkies28.K28Z032.datum081.root Elkies28.K28Z032.datum082.root Elkies28.K28Z032.datum083.root
    79498 79499 79500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum081 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum081 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum081 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum082 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum082 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum082 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum083 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum083 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum083 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146926) =
      [(79498, 2), (79499, 2), (79500, 2)])

/-- Fully split scalar CSR row 146927, above 1014833. -/
theorem row_146927 : ordinaryPi (FullData.A.row (146927 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1014833) := ⟨Elkies28.K28Z032.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146927 : Fin 149155) 1014833
    Elkies28.K28Z032.datum095.translatedRoot Elkies28.K28Z032.datum096.translatedRoot Elkies28.K28Z032.datum097.translatedRoot
    Elkies28.K28Z032.datum095.exponent Elkies28.K28Z032.datum096.exponent Elkies28.K28Z032.datum097.exponent
    Elkies28.K28Z032.datum095.root Elkies28.K28Z032.datum096.root Elkies28.K28Z032.datum097.root
    79512 79513 79514
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum095 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum095 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum095 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum096 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum096 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum096 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum097 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum097 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum097 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79514, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146927) =
      [(79512, 2), (79513, 2), (79514, 2)])

/-- Fully split scalar CSR row 146928, above 1014887. -/
theorem row_146928 : ordinaryPi (FullData.A.row (146928 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1014887) := ⟨Elkies28.K28Z032.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146928 : Fin 149155) 1014887
    Elkies28.K28Z032.datum099.translatedRoot Elkies28.K28Z032.datum100.translatedRoot Elkies28.K28Z032.datum101.translatedRoot
    Elkies28.K28Z032.datum099.exponent Elkies28.K28Z032.datum100.exponent Elkies28.K28Z032.datum101.exponent
    Elkies28.K28Z032.datum099.root Elkies28.K28Z032.datum100.root Elkies28.K28Z032.datum101.root
    79516 79517 79518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum099 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum099 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum099 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum100 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum100 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum100 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum101 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum101 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum101 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146928) =
      [(79516, 2), (79517, 2), (79518, 2)])

/-- Fully split scalar CSR row 146929, above 1014953. -/
theorem row_146929 : ordinaryPi (FullData.A.row (146929 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1014953) := ⟨Elkies28.K28Z032.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146929 : Fin 149155) 1014953
    Elkies28.K28Z032.datum103.translatedRoot Elkies28.K28Z032.datum104.translatedRoot Elkies28.K28Z032.datum105.translatedRoot
    Elkies28.K28Z032.datum103.exponent Elkies28.K28Z032.datum104.exponent Elkies28.K28Z032.datum105.exponent
    Elkies28.K28Z032.datum103.root Elkies28.K28Z032.datum104.root Elkies28.K28Z032.datum105.root
    79520 79521 79522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum103 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum103 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum103 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum104 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum104 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum104 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum105 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum105 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum105 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146929) =
      [(79520, 2), (79521, 2), (79522, 2)])

/-- Fully split scalar CSR row 146930, above 1015057. -/
theorem row_146930 : ordinaryPi (FullData.A.row (146930 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1015057) := ⟨Elkies28.K28Z032.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146930 : Fin 149155) 1015057
    Elkies28.K28Z032.datum110.translatedRoot Elkies28.K28Z032.datum111.translatedRoot Elkies28.K28Z032.datum112.translatedRoot
    Elkies28.K28Z032.datum110.exponent Elkies28.K28Z032.datum111.exponent Elkies28.K28Z032.datum112.exponent
    Elkies28.K28Z032.datum110.root Elkies28.K28Z032.datum111.root Elkies28.K28Z032.datum112.root
    79527 79528 79529
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum110 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum110 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum110 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum111 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum111 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum111 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum112 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum112 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum112 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79529, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146930) =
      [(79527, 2), (79528, 2), (79529, 2)])

/-- Fully split scalar CSR row 146931, above 1015067. -/
theorem row_146931 : ordinaryPi (FullData.A.row (146931 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1015067) := ⟨Elkies28.K28Z032.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146931 : Fin 149155) 1015067
    Elkies28.K28Z032.datum113.translatedRoot Elkies28.K28Z032.datum114.translatedRoot Elkies28.K28Z032.datum115.translatedRoot
    Elkies28.K28Z032.datum113.exponent Elkies28.K28Z032.datum114.exponent Elkies28.K28Z032.datum115.exponent
    Elkies28.K28Z032.datum113.root Elkies28.K28Z032.datum114.root Elkies28.K28Z032.datum115.root
    79530 79531 79532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum113 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum113 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum113 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum114 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum114 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum114 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum115 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum115 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum115 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146931) =
      [(79530, 2), (79531, 2), (79532, 2)])

/-- Fully split scalar CSR row 146932, above 1015139. -/
theorem row_146932 : ordinaryPi (FullData.A.row (146932 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1015139) := ⟨Elkies28.K28Z032.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146932 : Fin 149155) 1015139
    Elkies28.K28Z032.datum120.translatedRoot Elkies28.K28Z032.datum121.translatedRoot Elkies28.K28Z032.datum122.translatedRoot
    Elkies28.K28Z032.datum120.exponent Elkies28.K28Z032.datum121.exponent Elkies28.K28Z032.datum122.exponent
    Elkies28.K28Z032.datum120.root Elkies28.K28Z032.datum121.root Elkies28.K28Z032.datum122.root
    79537 79538 79539
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum120 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum120 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum120 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum121 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum121 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum121 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum122 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum122 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum122 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79539, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146932) =
      [(79537, 2), (79538, 2), (79539, 2)])

/-- Fully split scalar CSR row 146933, above 1015207. -/
theorem row_146933 : ordinaryPi (FullData.A.row (146933 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1015207) := ⟨Elkies28.K28Z032.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146933 : Fin 149155) 1015207
    Elkies28.K28Z032.datum126.translatedRoot Elkies28.K28Z032.datum127.translatedRoot Elkies28.K28Z032.datum128.translatedRoot
    Elkies28.K28Z032.datum126.exponent Elkies28.K28Z032.datum127.exponent Elkies28.K28Z032.datum128.exponent
    Elkies28.K28Z032.datum126.root Elkies28.K28Z032.datum127.root Elkies28.K28Z032.datum128.root
    79543 79544 79545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum126 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum126 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum126 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum127 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum127 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum127 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum128 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum128 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum128 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146933) =
      [(79543, 2), (79544, 2), (79545, 2)])

/-- Fully split scalar CSR row 146934, above 1015309. -/
theorem row_146934 : ordinaryPi (FullData.A.row (146934 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1015309) := ⟨Elkies28.K28Z032.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146934 : Fin 149155) 1015309
    Elkies28.K28Z032.datum129.translatedRoot Elkies28.K28Z032.datum130.translatedRoot Elkies28.K28Z032.datum131.translatedRoot
    Elkies28.K28Z032.datum129.exponent Elkies28.K28Z032.datum130.exponent Elkies28.K28Z032.datum131.exponent
    Elkies28.K28Z032.datum129.root Elkies28.K28Z032.datum130.root Elkies28.K28Z032.datum131.root
    79546 79547 79548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum129 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum129 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum129 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum130 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum130 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum130 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum131 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum131 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum131 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146934) =
      [(79546, 2), (79547, 2), (79548, 2)])

/-- Fully split scalar CSR row 146935, above 1015349. -/
theorem row_146935 : ordinaryPi (FullData.A.row (146935 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1015349) := ⟨Elkies28.K28Z032.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146935 : Fin 149155) 1015349
    Elkies28.K28Z032.datum132.translatedRoot Elkies28.K28Z032.datum133.translatedRoot Elkies28.K28Z032.datum134.translatedRoot
    Elkies28.K28Z032.datum132.exponent Elkies28.K28Z032.datum133.exponent Elkies28.K28Z032.datum134.exponent
    Elkies28.K28Z032.datum132.root Elkies28.K28Z032.datum133.root Elkies28.K28Z032.datum134.root
    79549 79550 79551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum132 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum132 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum132 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum133 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum133 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum133 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum134 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum134 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum134 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146935) =
      [(79549, 2), (79550, 2), (79551, 2)])

/-- Fully split scalar CSR row 146936, above 1015369. -/
theorem row_146936 : ordinaryPi (FullData.A.row (146936 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1015369) := ⟨Elkies28.K28Z032.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146936 : Fin 149155) 1015369
    Elkies28.K28Z032.datum137.translatedRoot Elkies28.K28Z032.datum138.translatedRoot Elkies28.K28Z032.datum139.translatedRoot
    Elkies28.K28Z032.datum137.exponent Elkies28.K28Z032.datum138.exponent Elkies28.K28Z032.datum139.exponent
    Elkies28.K28Z032.datum137.root Elkies28.K28Z032.datum138.root Elkies28.K28Z032.datum139.root
    79554 79555 79556
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum137 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum137 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum137 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum138 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum138 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum138 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum139 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum139 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum139 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79556, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146936) =
      [(79554, 2), (79555, 2), (79556, 2)])

/-- Fully split scalar CSR row 146937, above 1015459. -/
theorem row_146937 : ordinaryPi (FullData.A.row (146937 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1015459) := ⟨Elkies28.K28Z032.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146937 : Fin 149155) 1015459
    Elkies28.K28Z032.datum144.translatedRoot Elkies28.K28Z032.datum145.translatedRoot Elkies28.K28Z032.datum146.translatedRoot
    Elkies28.K28Z032.datum144.exponent Elkies28.K28Z032.datum145.exponent Elkies28.K28Z032.datum146.exponent
    Elkies28.K28Z032.datum144.root Elkies28.K28Z032.datum145.root Elkies28.K28Z032.datum146.root
    79561 79562 79563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum144 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum144 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum144 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum145 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum145 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum145 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum146 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum146 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum146 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146937) =
      [(79561, 2), (79562, 2), (79563, 2)])

/-- Fully split scalar CSR row 146938, above 1015523. -/
theorem row_146938 : ordinaryPi (FullData.A.row (146938 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1015523) := ⟨Elkies28.K28Z032.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146938 : Fin 149155) 1015523
    Elkies28.K28Z032.datum151.translatedRoot Elkies28.K28Z032.datum152.translatedRoot Elkies28.K28Z032.datum153.translatedRoot
    Elkies28.K28Z032.datum151.exponent Elkies28.K28Z032.datum152.exponent Elkies28.K28Z032.datum153.exponent
    Elkies28.K28Z032.datum151.root Elkies28.K28Z032.datum152.root Elkies28.K28Z032.datum153.root
    79568 79569 79570
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum151 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum151 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum151 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum152 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum152 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum152 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum153 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum153 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum153 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79570, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146938) =
      [(79568, 2), (79569, 2), (79570, 2)])

/-- Fully split scalar CSR row 146939, above 1015541. -/
theorem row_146939 : ordinaryPi (FullData.A.row (146939 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1015541) := ⟨Elkies28.K28Z032.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146939 : Fin 149155) 1015541
    Elkies28.K28Z032.datum154.translatedRoot Elkies28.K28Z032.datum155.translatedRoot Elkies28.K28Z032.datum156.translatedRoot
    Elkies28.K28Z032.datum154.exponent Elkies28.K28Z032.datum155.exponent Elkies28.K28Z032.datum156.exponent
    Elkies28.K28Z032.datum154.root Elkies28.K28Z032.datum155.root Elkies28.K28Z032.datum156.root
    79571 79572 79573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum154 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum154 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum154 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum155 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum155 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum155 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum156 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum156 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum156 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146939) =
      [(79571, 2), (79572, 2), (79573, 2)])

/-- Fully split scalar CSR row 146940, above 1015813. -/
theorem row_146940 : ordinaryPi (FullData.A.row (146940 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1015813) := ⟨Elkies28.K28Z032.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146940 : Fin 149155) 1015813
    Elkies28.K28Z032.datum169.translatedRoot Elkies28.K28Z032.datum170.translatedRoot Elkies28.K28Z032.datum171.translatedRoot
    Elkies28.K28Z032.datum169.exponent Elkies28.K28Z032.datum170.exponent Elkies28.K28Z032.datum171.exponent
    Elkies28.K28Z032.datum169.root Elkies28.K28Z032.datum170.root Elkies28.K28Z032.datum171.root
    79586 79587 79588
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum169 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum169 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum169 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum170 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum170 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum170 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum171 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum171 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum171 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79588, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146940) =
      [(79586, 2), (79587, 2), (79588, 2)])

/-- Fully split scalar CSR row 146941, above 1015919. -/
theorem row_146941 : ordinaryPi (FullData.A.row (146941 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1015919) := ⟨Elkies28.K28Z032.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146941 : Fin 149155) 1015919
    Elkies28.K28Z032.datum179.translatedRoot Elkies28.K28Z032.datum180.translatedRoot Elkies28.K28Z032.datum181.translatedRoot
    Elkies28.K28Z032.datum179.exponent Elkies28.K28Z032.datum180.exponent Elkies28.K28Z032.datum181.exponent
    Elkies28.K28Z032.datum179.root Elkies28.K28Z032.datum180.root Elkies28.K28Z032.datum181.root
    79596 79597 79598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum179 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum179 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum179 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum180 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum180 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum180 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum181 ∈ Elkies28.K28C397.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum181 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum181 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146941) =
      [(79596, 2), (79597, 2), (79598, 2)])

/-- Fully split scalar CSR row 146942, above 1015981. -/
theorem row_146942 : ordinaryPi (FullData.A.row (146942 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1015981) := ⟨Elkies28.K28Z032.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146942 : Fin 149155) 1015981
    Elkies28.K28Z032.datum183.translatedRoot Elkies28.K28Z032.datum184.translatedRoot Elkies28.K28Z032.datum185.translatedRoot
    Elkies28.K28Z032.datum183.exponent Elkies28.K28Z032.datum184.exponent Elkies28.K28Z032.datum185.exponent
    Elkies28.K28Z032.datum183.root Elkies28.K28Z032.datum184.root Elkies28.K28Z032.datum185.root
    79600 79601 79602
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum183 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum183 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum183 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum184 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum184 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum184 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum185 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum185 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum185 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79602, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146942) =
      [(79600, 2), (79601, 2), (79602, 2)])

/-- Fully split scalar CSR row 146943, above 1016023. -/
theorem row_146943 : ordinaryPi (FullData.A.row (146943 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1016023) := ⟨Elkies28.K28Z032.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146943 : Fin 149155) 1016023
    Elkies28.K28Z032.datum187.translatedRoot Elkies28.K28Z032.datum188.translatedRoot Elkies28.K28Z032.datum189.translatedRoot
    Elkies28.K28Z032.datum187.exponent Elkies28.K28Z032.datum188.exponent Elkies28.K28Z032.datum189.exponent
    Elkies28.K28Z032.datum187.root Elkies28.K28Z032.datum188.root Elkies28.K28Z032.datum189.root
    79604 79605 79606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum187 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum187 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum187 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum188 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum188 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum188 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum189 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum189 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum189 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146943) =
      [(79604, 2), (79605, 2), (79606, 2)])

/-- Fully split scalar CSR row 146944, above 1016137. -/
theorem row_146944 : ordinaryPi (FullData.A.row (146944 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1016137) := ⟨Elkies28.K28Z032.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146944 : Fin 149155) 1016137
    Elkies28.K28Z032.datum195.translatedRoot Elkies28.K28Z032.datum196.translatedRoot Elkies28.K28Z032.datum197.translatedRoot
    Elkies28.K28Z032.datum195.exponent Elkies28.K28Z032.datum196.exponent Elkies28.K28Z032.datum197.exponent
    Elkies28.K28Z032.datum195.root Elkies28.K28Z032.datum196.root Elkies28.K28Z032.datum197.root
    79612 79613 79614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum195 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum195 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum195 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum196 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum196 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum196 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum197 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum197 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum197 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146944) =
      [(79612, 2), (79613, 2), (79614, 2)])

/-- Fully split scalar CSR row 146945, above 1016143. -/
theorem row_146945 : ordinaryPi (FullData.A.row (146945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1016143) := ⟨Elkies28.K28Z032.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146945 : Fin 149155) 1016143
    Elkies28.K28Z032.datum198.translatedRoot Elkies28.K28Z032.datum199.translatedRoot Elkies28.K28Z032.datum200.translatedRoot
    Elkies28.K28Z032.datum198.exponent Elkies28.K28Z032.datum199.exponent Elkies28.K28Z032.datum200.exponent
    Elkies28.K28Z032.datum198.root Elkies28.K28Z032.datum199.root Elkies28.K28Z032.datum200.root
    79615 79616 79617
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum198 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum198 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum198 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum199 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum199 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum199 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum200 ∈ Elkies28.K28C398.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum200 ∈ Elkies28.K28T00N049.rawData := by
        rw [Elkies28.K28T00N049.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum200 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨79617, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146945) =
      [(79615, 2), (79616, 2), (79617, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
