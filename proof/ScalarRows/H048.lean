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
/-- Fully split scalar CSR row 138446, above 335381. -/
theorem row_138446 : ordinaryPi (FullData.A.row (138446 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 335381) := ⟨Elkies28.K28Q028.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138446 : Fin 149155) 335381
    Elkies28.K28Q028.datum178.translatedRoot Elkies28.K28Q028.datum179.translatedRoot Elkies28.K28Q028.datum180.translatedRoot
    Elkies28.K28Q028.datum178.exponent Elkies28.K28Q028.datum179.exponent Elkies28.K28Q028.datum180.exponent
    Elkies28.K28Q028.datum178.root Elkies28.K28Q028.datum179.root Elkies28.K28Q028.datum180.root
    28795 28796 28797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum178 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum178 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum178 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum179 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum179 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum180 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum180 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138446) =
      [(28795, 2), (28796, 2), (28797, 2)])

/-- Fully split scalar CSR row 138447, above 335411. -/
theorem row_138447 : ordinaryPi (FullData.A.row (138447 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 335411) := ⟨Elkies28.K28Q028.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138447 : Fin 149155) 335411
    Elkies28.K28Q028.datum181.translatedRoot Elkies28.K28Q028.datum182.translatedRoot Elkies28.K28Q028.datum183.translatedRoot
    Elkies28.K28Q028.datum181.exponent Elkies28.K28Q028.datum182.exponent Elkies28.K28Q028.datum183.exponent
    Elkies28.K28Q028.datum181.root Elkies28.K28Q028.datum182.root Elkies28.K28Q028.datum183.root
    28798 28799 28800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum181 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum181 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum182 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum182 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum183 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum183 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138447) =
      [(28798, 2), (28799, 2), (28800, 2)])

/-- Fully split scalar CSR row 138448, above 335477. -/
theorem row_138448 : ordinaryPi (FullData.A.row (138448 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 335477) := ⟨Elkies28.K28Q028.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138448 : Fin 149155) 335477
    Elkies28.K28Q028.datum189.translatedRoot Elkies28.K28Q028.datum190.translatedRoot Elkies28.K28Q028.datum191.translatedRoot
    Elkies28.K28Q028.datum189.exponent Elkies28.K28Q028.datum190.exponent Elkies28.K28Q028.datum191.exponent
    Elkies28.K28Q028.datum189.root Elkies28.K28Q028.datum190.root Elkies28.K28Q028.datum191.root
    28806 28807 28808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum189 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum189 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum190 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum190 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum190 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum191 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum191 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum191 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138448) =
      [(28806, 2), (28807, 2), (28808, 2)])

/-- Fully split scalar CSR row 138449, above 335507. -/
theorem row_138449 : ordinaryPi (FullData.A.row (138449 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 335507) := ⟨Elkies28.K28Q028.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138449 : Fin 149155) 335507
    Elkies28.K28Q028.datum192.translatedRoot Elkies28.K28Q028.datum193.translatedRoot Elkies28.K28Q028.datum194.translatedRoot
    Elkies28.K28Q028.datum192.exponent Elkies28.K28Q028.datum193.exponent Elkies28.K28Q028.datum194.exponent
    Elkies28.K28Q028.datum192.root Elkies28.K28Q028.datum193.root Elkies28.K28Q028.datum194.root
    28809 28810 28811
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum192 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum192 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum192 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum193 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum193 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum194 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum194 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28811, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138449) =
      [(28809, 2), (28810, 2), (28811, 2)])

/-- Fully split scalar CSR row 138450, above 335681. -/
theorem row_138450 : ordinaryPi (FullData.A.row (138450 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 335681) := ⟨Elkies28.K28Q028.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138450 : Fin 149155) 335681
    Elkies28.K28Q028.datum205.translatedRoot Elkies28.K28Q028.datum206.translatedRoot Elkies28.K28Q028.datum207.translatedRoot
    Elkies28.K28Q028.datum205.exponent Elkies28.K28Q028.datum206.exponent Elkies28.K28Q028.datum207.exponent
    Elkies28.K28Q028.datum205.root Elkies28.K28Q028.datum206.root Elkies28.K28Q028.datum207.root
    28822 28823 28824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum205 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum205 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum205 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum206 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum206 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum207 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum207 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138450) =
      [(28822, 2), (28823, 2), (28824, 2)])

/-- Fully split scalar CSR row 138451, above 335821. -/
theorem row_138451 : ordinaryPi (FullData.A.row (138451 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 335821) := ⟨Elkies28.K28Q028.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138451 : Fin 149155) 335821
    Elkies28.K28Q028.datum215.translatedRoot Elkies28.K28Q028.datum216.translatedRoot Elkies28.K28Q028.datum217.translatedRoot
    Elkies28.K28Q028.datum215.exponent Elkies28.K28Q028.datum216.exponent Elkies28.K28Q028.datum217.exponent
    Elkies28.K28Q028.datum215.root Elkies28.K28Q028.datum216.root Elkies28.K28Q028.datum217.root
    28832 28833 28834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum215 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum215 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum216 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum216 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum217 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum217 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138451) =
      [(28832, 2), (28833, 2), (28834, 2)])

/-- Fully split scalar CSR row 138452, above 335897. -/
theorem row_138452 : ordinaryPi (FullData.A.row (138452 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 335897) := ⟨Elkies28.K28Q028.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138452 : Fin 149155) 335897
    Elkies28.K28Q028.datum220.translatedRoot Elkies28.K28Q028.datum221.translatedRoot Elkies28.K28Q028.datum222.translatedRoot
    Elkies28.K28Q028.datum220.exponent Elkies28.K28Q028.datum221.exponent Elkies28.K28Q028.datum222.exponent
    Elkies28.K28Q028.datum220.root Elkies28.K28Q028.datum221.root Elkies28.K28Q028.datum222.root
    28837 28838 28839
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum220 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum220 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum220 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum221 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum221 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum222 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum222 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28839, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138452) =
      [(28837, 2), (28838, 2), (28839, 2)])

/-- Fully split scalar CSR row 138453, above 336109. -/
theorem row_138453 : ordinaryPi (FullData.A.row (138453 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 336109) := ⟨Elkies28.K28Q028.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138453 : Fin 149155) 336109
    Elkies28.K28Q028.datum227.translatedRoot Elkies28.K28Q028.datum228.translatedRoot Elkies28.K28Q028.datum229.translatedRoot
    Elkies28.K28Q028.datum227.exponent Elkies28.K28Q028.datum228.exponent Elkies28.K28Q028.datum229.exponent
    Elkies28.K28Q028.datum227.root Elkies28.K28Q028.datum228.root Elkies28.K28Q028.datum229.root
    28844 28845 28846
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum227 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum227 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum227 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum228 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum228 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum229 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum229 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum229 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28846, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138453) =
      [(28844, 2), (28845, 2), (28846, 2)])

/-- Fully split scalar CSR row 138454, above 336199. -/
theorem row_138454 : ordinaryPi (FullData.A.row (138454 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 336199) := ⟨Elkies28.K28Q028.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138454 : Fin 149155) 336199
    Elkies28.K28Q028.datum236.translatedRoot Elkies28.K28Q028.datum237.translatedRoot Elkies28.K28Q028.datum238.translatedRoot
    Elkies28.K28Q028.datum236.exponent Elkies28.K28Q028.datum237.exponent Elkies28.K28Q028.datum238.exponent
    Elkies28.K28Q028.datum236.root Elkies28.K28Q028.datum237.root Elkies28.K28Q028.datum238.root
    28853 28854 28855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum236 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum236 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum237 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum237 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum237 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum238 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum238 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum238 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138454) =
      [(28853, 2), (28854, 2), (28855, 2)])

/-- Fully split scalar CSR row 138455, above 336223. -/
theorem row_138455 : ordinaryPi (FullData.A.row (138455 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 336223) := ⟨Elkies28.K28Q028.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138455 : Fin 149155) 336223
    Elkies28.K28Q028.datum240.translatedRoot Elkies28.K28Q028.datum241.translatedRoot Elkies28.K28Q028.datum242.translatedRoot
    Elkies28.K28Q028.datum240.exponent Elkies28.K28Q028.datum241.exponent Elkies28.K28Q028.datum242.exponent
    Elkies28.K28Q028.datum240.root Elkies28.K28Q028.datum241.root Elkies28.K28Q028.datum242.root
    28857 28858 28859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum240 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum240 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum240 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum241 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum241 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum241 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum242 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum242 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138455) =
      [(28857, 2), (28858, 2), (28859, 2)])

/-- Fully split scalar CSR row 138456, above 336227. -/
theorem row_138456 : ordinaryPi (FullData.A.row (138456 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 336227) := ⟨Elkies28.K28Q028.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138456 : Fin 149155) 336227
    Elkies28.K28Q028.datum243.translatedRoot Elkies28.K28Q028.datum244.translatedRoot Elkies28.K28Q028.datum245.translatedRoot
    Elkies28.K28Q028.datum243.exponent Elkies28.K28Q028.datum244.exponent Elkies28.K28Q028.datum245.exponent
    Elkies28.K28Q028.datum243.root Elkies28.K28Q028.datum244.root Elkies28.K28Q028.datum245.root
    28860 28861 28862
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum243 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum243 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum244 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum244 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum245 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum245 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28862, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138456) =
      [(28860, 2), (28861, 2), (28862, 2)])

/-- Fully split scalar CSR row 138457, above 336373. -/
theorem row_138457 : ordinaryPi (FullData.A.row (138457 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 336373) := ⟨Elkies28.K28Q028.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138457 : Fin 149155) 336373
    Elkies28.K28Q028.datum252.translatedRoot Elkies28.K28Q028.datum253.translatedRoot Elkies28.K28Q028.datum254.translatedRoot
    Elkies28.K28Q028.datum252.exponent Elkies28.K28Q028.datum253.exponent Elkies28.K28Q028.datum254.exponent
    Elkies28.K28Q028.datum252.root Elkies28.K28Q028.datum253.root Elkies28.K28Q028.datum254.root
    28869 28870 28871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum252 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum252 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum253 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum253 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum254 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum254 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138457) =
      [(28869, 2), (28870, 2), (28871, 2)])

/-- Fully split scalar CSR row 138458, above 336437. -/
theorem row_138458 : ordinaryPi (FullData.A.row (138458 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 336437) := ⟨Elkies28.K28Q028.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138458 : Fin 149155) 336437
    Elkies28.K28Q028.datum257.translatedRoot Elkies28.K28Q028.datum258.translatedRoot Elkies28.K28Q028.datum259.translatedRoot
    Elkies28.K28Q028.datum257.exponent Elkies28.K28Q028.datum258.exponent Elkies28.K28Q028.datum259.exponent
    Elkies28.K28Q028.datum257.root Elkies28.K28Q028.datum258.root Elkies28.K28Q028.datum259.root
    28874 28875 28876
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum257 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum257 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum258 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum258 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum259 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum259 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum259 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28876, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138458) =
      [(28874, 2), (28875, 2), (28876, 2)])

/-- Fully split scalar CSR row 138459, above 336491. -/
theorem row_138459 : ordinaryPi (FullData.A.row (138459 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 336491) := ⟨Elkies28.K28Q028.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138459 : Fin 149155) 336491
    Elkies28.K28Q028.datum260.translatedRoot Elkies28.K28Q028.datum261.translatedRoot Elkies28.K28Q028.datum262.translatedRoot
    Elkies28.K28Q028.datum260.exponent Elkies28.K28Q028.datum261.exponent Elkies28.K28Q028.datum262.exponent
    Elkies28.K28Q028.datum260.root Elkies28.K28Q028.datum261.root Elkies28.K28Q028.datum262.root
    28877 28878 28879
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum260 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum260 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum261 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum261 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum261 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum262 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum262 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum262 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28879, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138459) =
      [(28877, 2), (28878, 2), (28879, 2)])

/-- Fully split scalar CSR row 138460, above 336571. -/
theorem row_138460 : ordinaryPi (FullData.A.row (138460 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 336571) := ⟨Elkies28.K28Q028.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138460 : Fin 149155) 336571
    Elkies28.K28Q028.datum267.translatedRoot Elkies28.K28Q028.datum268.translatedRoot Elkies28.K28Q028.datum269.translatedRoot
    Elkies28.K28Q028.datum267.exponent Elkies28.K28Q028.datum268.exponent Elkies28.K28Q028.datum269.exponent
    Elkies28.K28Q028.datum267.root Elkies28.K28Q028.datum268.root Elkies28.K28Q028.datum269.root
    28884 28885 28886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum267 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum267 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum268 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum268 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum269 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum269 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138460) =
      [(28884, 2), (28885, 2), (28886, 2)])

/-- Fully split scalar CSR row 138461, above 336593. -/
theorem row_138461 : ordinaryPi (FullData.A.row (138461 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 336593) := ⟨Elkies28.K28Q028.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138461 : Fin 149155) 336593
    Elkies28.K28Q028.datum272.translatedRoot Elkies28.K28Q028.datum273.translatedRoot Elkies28.K28Q028.datum274.translatedRoot
    Elkies28.K28Q028.datum272.exponent Elkies28.K28Q028.datum273.exponent Elkies28.K28Q028.datum274.exponent
    Elkies28.K28Q028.datum272.root Elkies28.K28Q028.datum273.root Elkies28.K28Q028.datum274.root
    28889 28890 28891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum272 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum272 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum273 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum273 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum274 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum274 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138461) =
      [(28889, 2), (28890, 2), (28891, 2)])

/-- Fully split scalar CSR row 138462, above 336649. -/
theorem row_138462 : ordinaryPi (FullData.A.row (138462 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 336649) := ⟨Elkies28.K28Q028.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138462 : Fin 149155) 336649
    Elkies28.K28Q028.datum279.translatedRoot Elkies28.K28Q028.datum280.translatedRoot Elkies28.K28Q028.datum281.translatedRoot
    Elkies28.K28Q028.datum279.exponent Elkies28.K28Q028.datum280.exponent Elkies28.K28Q028.datum281.exponent
    Elkies28.K28Q028.datum279.root Elkies28.K28Q028.datum280.root Elkies28.K28Q028.datum281.root
    28896 28897 28898
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum279 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum279 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum280 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum280 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum280 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum281 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum281 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum281 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28898, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138462) =
      [(28896, 2), (28897, 2), (28898, 2)])

/-- Fully split scalar CSR row 138463, above 336689. -/
theorem row_138463 : ordinaryPi (FullData.A.row (138463 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 336689) := ⟨Elkies28.K28Q028.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138463 : Fin 149155) 336689
    Elkies28.K28Q028.datum284.translatedRoot Elkies28.K28Q028.datum285.translatedRoot Elkies28.K28Q028.datum286.translatedRoot
    Elkies28.K28Q028.datum284.exponent Elkies28.K28Q028.datum285.exponent Elkies28.K28Q028.datum286.exponent
    Elkies28.K28Q028.datum284.root Elkies28.K28Q028.datum285.root Elkies28.K28Q028.datum286.root
    28901 28902 28903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum284 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum284 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum285 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum285 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum285 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum286 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum286 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum286 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138463) =
      [(28901, 2), (28902, 2), (28903, 2)])

/-- Fully split scalar CSR row 138464, above 336961. -/
theorem row_138464 : ordinaryPi (FullData.A.row (138464 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 336961) := ⟨Elkies28.K28Q028.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138464 : Fin 149155) 336961
    Elkies28.K28Q028.datum300.translatedRoot Elkies28.K28Q028.datum301.translatedRoot Elkies28.K28Q028.datum302.translatedRoot
    Elkies28.K28Q028.datum300.exponent Elkies28.K28Q028.datum301.exponent Elkies28.K28Q028.datum302.exponent
    Elkies28.K28Q028.datum300.root Elkies28.K28Q028.datum301.root Elkies28.K28Q028.datum302.root
    28917 28918 28919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum300 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum300 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum300 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum301 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum301 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum302 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum302 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum302 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138464) =
      [(28917, 2), (28918, 2), (28919, 2)])

/-- Fully split scalar CSR row 138465, above 336977. -/
theorem row_138465 : ordinaryPi (FullData.A.row (138465 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 336977) := ⟨Elkies28.K28Q028.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138465 : Fin 149155) 336977
    Elkies28.K28Q028.datum303.translatedRoot Elkies28.K28Q028.datum304.translatedRoot Elkies28.K28Q028.datum305.translatedRoot
    Elkies28.K28Q028.datum303.exponent Elkies28.K28Q028.datum304.exponent Elkies28.K28Q028.datum305.exponent
    Elkies28.K28Q028.datum303.root Elkies28.K28Q028.datum304.root Elkies28.K28Q028.datum305.root
    28920 28921 28922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum303 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum303 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum304 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum304 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum305 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum305 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138465) =
      [(28920, 2), (28921, 2), (28922, 2)])

/-- Fully split scalar CSR row 138466, above 337121. -/
theorem row_138466 : ordinaryPi (FullData.A.row (138466 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337121) := ⟨Elkies28.K28Q028.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138466 : Fin 149155) 337121
    Elkies28.K28Q028.datum317.translatedRoot Elkies28.K28Q028.datum318.translatedRoot Elkies28.K28Q028.datum319.translatedRoot
    Elkies28.K28Q028.datum317.exponent Elkies28.K28Q028.datum318.exponent Elkies28.K28Q028.datum319.exponent
    Elkies28.K28Q028.datum317.root Elkies28.K28Q028.datum318.root Elkies28.K28Q028.datum319.root
    28934 28935 28936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum317 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum317 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum318 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum318 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum319 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum319 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138466) =
      [(28934, 2), (28935, 2), (28936, 2)])

/-- Fully split scalar CSR row 138467, above 337261. -/
theorem row_138467 : ordinaryPi (FullData.A.row (138467 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337261) := ⟨Elkies28.K28Q028.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138467 : Fin 149155) 337261
    Elkies28.K28Q028.datum323.translatedRoot Elkies28.K28Q028.datum324.translatedRoot Elkies28.K28Q028.datum325.translatedRoot
    Elkies28.K28Q028.datum323.exponent Elkies28.K28Q028.datum324.exponent Elkies28.K28Q028.datum325.exponent
    Elkies28.K28Q028.datum323.root Elkies28.K28Q028.datum324.root Elkies28.K28Q028.datum325.root
    28940 28941 28942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum323 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum323 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum324 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum324 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum325 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum325 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138467) =
      [(28940, 2), (28941, 2), (28942, 2)])

/-- Fully split scalar CSR row 138468, above 337301. -/
theorem row_138468 : ordinaryPi (FullData.A.row (138468 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337301) := ⟨Elkies28.K28Q028.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138468 : Fin 149155) 337301
    Elkies28.K28Q028.datum328.translatedRoot Elkies28.K28Q028.datum329.translatedRoot Elkies28.K28Q028.datum330.translatedRoot
    Elkies28.K28Q028.datum328.exponent Elkies28.K28Q028.datum329.exponent Elkies28.K28Q028.datum330.exponent
    Elkies28.K28Q028.datum328.root Elkies28.K28Q028.datum329.root Elkies28.K28Q028.datum330.root
    28945 28946 28947
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum328 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum328 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum329 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum329 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum330 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum330 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28947, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138468) =
      [(28945, 2), (28946, 2), (28947, 2)])

/-- Fully split scalar CSR row 138469, above 337349. -/
theorem row_138469 : ordinaryPi (FullData.A.row (138469 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337349) := ⟨Elkies28.K28Q028.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138469 : Fin 149155) 337349
    Elkies28.K28Q028.datum332.translatedRoot Elkies28.K28Q028.datum333.translatedRoot Elkies28.K28Q028.datum334.translatedRoot
    Elkies28.K28Q028.datum332.exponent Elkies28.K28Q028.datum333.exponent Elkies28.K28Q028.datum334.exponent
    Elkies28.K28Q028.datum332.root Elkies28.K28Q028.datum333.root Elkies28.K28Q028.datum334.root
    28949 28950 28951
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum332 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum332 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum333 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum333 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum334 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum334 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28951, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138469) =
      [(28949, 2), (28950, 2), (28951, 2)])

/-- Fully split scalar CSR row 138470, above 337361. -/
theorem row_138470 : ordinaryPi (FullData.A.row (138470 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337361) := ⟨Elkies28.K28Q028.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138470 : Fin 149155) 337361
    Elkies28.K28Q028.datum335.translatedRoot Elkies28.K28Q028.datum336.translatedRoot Elkies28.K28Q028.datum337.translatedRoot
    Elkies28.K28Q028.datum335.exponent Elkies28.K28Q028.datum336.exponent Elkies28.K28Q028.datum337.exponent
    Elkies28.K28Q028.datum335.root Elkies28.K28Q028.datum336.root Elkies28.K28Q028.datum337.root
    28952 28953 28954
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum335 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum335 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum336 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum336 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum337 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum337 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28954, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138470) =
      [(28952, 2), (28953, 2), (28954, 2)])

/-- Fully split scalar CSR row 138471, above 337367. -/
theorem row_138471 : ordinaryPi (FullData.A.row (138471 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337367) := ⟨Elkies28.K28Q028.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138471 : Fin 149155) 337367
    Elkies28.K28Q028.datum338.translatedRoot Elkies28.K28Q028.datum339.translatedRoot Elkies28.K28Q028.datum340.translatedRoot
    Elkies28.K28Q028.datum338.exponent Elkies28.K28Q028.datum339.exponent Elkies28.K28Q028.datum340.exponent
    Elkies28.K28Q028.datum338.root Elkies28.K28Q028.datum339.root Elkies28.K28Q028.datum340.root
    28955 28956 28957
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum338 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum338 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum338 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum339 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum339 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum339 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum340 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum340 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28957, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138471) =
      [(28955, 2), (28956, 2), (28957, 2)])

/-- Fully split scalar CSR row 138472, above 337511. -/
theorem row_138472 : ordinaryPi (FullData.A.row (138472 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337511) := ⟨Elkies28.K28Q028.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138472 : Fin 149155) 337511
    Elkies28.K28Q028.datum346.translatedRoot Elkies28.K28Q028.datum347.translatedRoot Elkies28.K28Q028.datum348.translatedRoot
    Elkies28.K28Q028.datum346.exponent Elkies28.K28Q028.datum347.exponent Elkies28.K28Q028.datum348.exponent
    Elkies28.K28Q028.datum346.root Elkies28.K28Q028.datum347.root Elkies28.K28Q028.datum348.root
    28963 28964 28965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum346 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum346 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum347 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum347 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum348 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum348 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138472) =
      [(28963, 2), (28964, 2), (28965, 2)])

/-- Fully split scalar CSR row 138473, above 337541. -/
theorem row_138473 : ordinaryPi (FullData.A.row (138473 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337541) := ⟨Elkies28.K28Q028.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138473 : Fin 149155) 337541
    Elkies28.K28Q028.datum350.translatedRoot Elkies28.K28Q028.datum351.translatedRoot Elkies28.K28Q028.datum352.translatedRoot
    Elkies28.K28Q028.datum350.exponent Elkies28.K28Q028.datum351.exponent Elkies28.K28Q028.datum352.exponent
    Elkies28.K28Q028.datum350.root Elkies28.K28Q028.datum351.root Elkies28.K28Q028.datum352.root
    28967 28968 28969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum350 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum350 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum351 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum351 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum351 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum352 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum352 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138473) =
      [(28967, 2), (28968, 2), (28969, 2)])

/-- Fully split scalar CSR row 138474, above 337607. -/
theorem row_138474 : ordinaryPi (FullData.A.row (138474 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337607) := ⟨Elkies28.K28Q028.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138474 : Fin 149155) 337607
    Elkies28.K28Q028.datum355.translatedRoot Elkies28.K28Q028.datum356.translatedRoot Elkies28.K28Q028.datum357.translatedRoot
    Elkies28.K28Q028.datum355.exponent Elkies28.K28Q028.datum356.exponent Elkies28.K28Q028.datum357.exponent
    Elkies28.K28Q028.datum355.root Elkies28.K28Q028.datum356.root Elkies28.K28Q028.datum357.root
    28972 28973 28974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum355 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum355 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum356 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum356 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum357 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum357 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138474) =
      [(28972, 2), (28973, 2), (28974, 2)])

/-- Fully split scalar CSR row 138475, above 337651. -/
theorem row_138475 : ordinaryPi (FullData.A.row (138475 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337651) := ⟨Elkies28.K28Q028.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138475 : Fin 149155) 337651
    Elkies28.K28Q028.datum359.translatedRoot Elkies28.K28Q028.datum360.translatedRoot Elkies28.K28Q028.datum361.translatedRoot
    Elkies28.K28Q028.datum359.exponent Elkies28.K28Q028.datum360.exponent Elkies28.K28Q028.datum361.exponent
    Elkies28.K28Q028.datum359.root Elkies28.K28Q028.datum360.root Elkies28.K28Q028.datum361.root
    28976 28977 28978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum359 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum359 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum360 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum360 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum361 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum361 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138475) =
      [(28976, 2), (28977, 2), (28978, 2)])

/-- Fully split scalar CSR row 138476, above 337669. -/
theorem row_138476 : ordinaryPi (FullData.A.row (138476 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337669) := ⟨Elkies28.K28Q028.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138476 : Fin 149155) 337669
    Elkies28.K28Q028.datum362.translatedRoot Elkies28.K28Q028.datum363.translatedRoot Elkies28.K28Q028.datum364.translatedRoot
    Elkies28.K28Q028.datum362.exponent Elkies28.K28Q028.datum363.exponent Elkies28.K28Q028.datum364.exponent
    Elkies28.K28Q028.datum362.root Elkies28.K28Q028.datum363.root Elkies28.K28Q028.datum364.root
    28979 28980 28981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum362 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum362 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum362 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum363 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum363 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum363 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum364 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum364 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum364 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138476) =
      [(28979, 2), (28980, 2), (28981, 2)])

/-- Fully split scalar CSR row 138477, above 337681. -/
theorem row_138477 : ordinaryPi (FullData.A.row (138477 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337681) := ⟨Elkies28.K28Q028.datum365.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138477 : Fin 149155) 337681
    Elkies28.K28Q028.datum365.translatedRoot Elkies28.K28Q028.datum366.translatedRoot Elkies28.K28Q028.datum367.translatedRoot
    Elkies28.K28Q028.datum365.exponent Elkies28.K28Q028.datum366.exponent Elkies28.K28Q028.datum367.exponent
    Elkies28.K28Q028.datum365.root Elkies28.K28Q028.datum366.root Elkies28.K28Q028.datum367.root
    28982 28983 28984
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum365 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum365 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum365 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum366 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum366 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum366 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum367 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum367 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum367 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28984, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138477) =
      [(28982, 2), (28983, 2), (28984, 2)])

/-- Fully split scalar CSR row 138478, above 337691. -/
theorem row_138478 : ordinaryPi (FullData.A.row (138478 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337691) := ⟨Elkies28.K28Q028.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138478 : Fin 149155) 337691
    Elkies28.K28Q028.datum368.translatedRoot Elkies28.K28Q028.datum369.translatedRoot Elkies28.K28Q028.datum370.translatedRoot
    Elkies28.K28Q028.datum368.exponent Elkies28.K28Q028.datum369.exponent Elkies28.K28Q028.datum370.exponent
    Elkies28.K28Q028.datum368.root Elkies28.K28Q028.datum369.root Elkies28.K28Q028.datum370.root
    28985 28986 28987
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum368 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum368 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum368 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum369 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum369 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum369 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum370 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum370 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum370 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28987, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138478) =
      [(28985, 2), (28986, 2), (28987, 2)])

/-- Fully split scalar CSR row 138479, above 337817. -/
theorem row_138479 : ordinaryPi (FullData.A.row (138479 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337817) := ⟨Elkies28.K28Q028.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138479 : Fin 149155) 337817
    Elkies28.K28Q028.datum376.translatedRoot Elkies28.K28Q028.datum377.translatedRoot Elkies28.K28Q028.datum378.translatedRoot
    Elkies28.K28Q028.datum376.exponent Elkies28.K28Q028.datum377.exponent Elkies28.K28Q028.datum378.exponent
    Elkies28.K28Q028.datum376.root Elkies28.K28Q028.datum377.root Elkies28.K28Q028.datum378.root
    28993 28994 28995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum376 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum376 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum377 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum377 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum377 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum378 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum378 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138479) =
      [(28993, 2), (28994, 2), (28995, 2)])

/-- Fully split scalar CSR row 138480, above 337853. -/
theorem row_138480 : ordinaryPi (FullData.A.row (138480 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337853) := ⟨Elkies28.K28Q028.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138480 : Fin 149155) 337853
    Elkies28.K28Q028.datum379.translatedRoot Elkies28.K28Q028.datum380.translatedRoot Elkies28.K28Q028.datum381.translatedRoot
    Elkies28.K28Q028.datum379.exponent Elkies28.K28Q028.datum380.exponent Elkies28.K28Q028.datum381.exponent
    Elkies28.K28Q028.datum379.root Elkies28.K28Q028.datum380.root Elkies28.K28Q028.datum381.root
    28996 28997 28998
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum379 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum379 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum379 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum380 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum380 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum380 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum381 ∈ Elkies28.K28C144.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum381 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28998, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138480) =
      [(28996, 2), (28997, 2), (28998, 2)])

/-- Fully split scalar CSR row 138481, above 337873. -/
theorem row_138481 : ordinaryPi (FullData.A.row (138481 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337873) := ⟨Elkies28.K28Q028.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138481 : Fin 149155) 337873
    Elkies28.K28Q028.datum383.translatedRoot Elkies28.K28Q028.datum384.translatedRoot Elkies28.K28Q028.datum385.translatedRoot
    Elkies28.K28Q028.datum383.exponent Elkies28.K28Q028.datum384.exponent Elkies28.K28Q028.datum385.exponent
    Elkies28.K28Q028.datum383.root Elkies28.K28Q028.datum384.root Elkies28.K28Q028.datum385.root
    29000 29001 29002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum383 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum383 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum384 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum384 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum384 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum385 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum385 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138481) =
      [(29000, 2), (29001, 2), (29002, 2)])

/-- Fully split scalar CSR row 138482, above 337969. -/
theorem row_138482 : ordinaryPi (FullData.A.row (138482 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 337969) := ⟨Elkies28.K28Q028.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138482 : Fin 149155) 337969
    Elkies28.K28Q028.datum389.translatedRoot Elkies28.K28Q028.datum390.translatedRoot Elkies28.K28Q028.datum391.translatedRoot
    Elkies28.K28Q028.datum389.exponent Elkies28.K28Q028.datum390.exponent Elkies28.K28Q028.datum391.exponent
    Elkies28.K28Q028.datum389.root Elkies28.K28Q028.datum390.root Elkies28.K28Q028.datum391.root
    29006 29007 29008
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum389 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum389 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum390 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum390 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum391 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum391 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29008, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138482) =
      [(29006, 2), (29007, 2), (29008, 2)])

/-- Fully split scalar CSR row 138483, above 338153. -/
theorem row_138483 : ordinaryPi (FullData.A.row (138483 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338153) := ⟨Elkies28.K28Q028.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138483 : Fin 149155) 338153
    Elkies28.K28Q028.datum398.translatedRoot Elkies28.K28Q028.datum399.translatedRoot Elkies28.K28Q029.datum000.translatedRoot
    Elkies28.K28Q028.datum398.exponent Elkies28.K28Q028.datum399.exponent Elkies28.K28Q029.datum000.exponent
    Elkies28.K28Q028.datum398.root Elkies28.K28Q028.datum399.root Elkies28.K28Q029.datum000.root
    29015 29016 29017
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum398 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum398 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum399 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum399 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum000 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum000 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum000 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29017, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138483) =
      [(29015, 2), (29016, 2), (29017, 2)])

/-- Fully split scalar CSR row 138484, above 338167. -/
theorem row_138484 : ordinaryPi (FullData.A.row (138484 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338167) := ⟨Elkies28.K28Q029.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138484 : Fin 149155) 338167
    Elkies28.K28Q029.datum002.translatedRoot Elkies28.K28Q029.datum003.translatedRoot Elkies28.K28Q029.datum004.translatedRoot
    Elkies28.K28Q029.datum002.exponent Elkies28.K28Q029.datum003.exponent Elkies28.K28Q029.datum004.exponent
    Elkies28.K28Q029.datum002.root Elkies28.K28Q029.datum003.root Elkies28.K28Q029.datum004.root
    29019 29020 29021
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum002 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum002 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum002 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum003 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum003 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum003 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum004 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum004 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum004 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29021, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138484) =
      [(29019, 2), (29020, 2), (29021, 2)])

/-- Fully split scalar CSR row 138485, above 338203. -/
theorem row_138485 : ordinaryPi (FullData.A.row (138485 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338203) := ⟨Elkies28.K28Q029.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138485 : Fin 149155) 338203
    Elkies28.K28Q029.datum007.translatedRoot Elkies28.K28Q029.datum008.translatedRoot Elkies28.K28Q029.datum009.translatedRoot
    Elkies28.K28Q029.datum007.exponent Elkies28.K28Q029.datum008.exponent Elkies28.K28Q029.datum009.exponent
    Elkies28.K28Q029.datum007.root Elkies28.K28Q029.datum008.root Elkies28.K28Q029.datum009.root
    29024 29025 29026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum007 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum007 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum008 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum008 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum009 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum009 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138485) =
      [(29024, 2), (29025, 2), (29026, 2)])

/-- Fully split scalar CSR row 138486, above 338231. -/
theorem row_138486 : ordinaryPi (FullData.A.row (138486 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338231) := ⟨Elkies28.K28Q029.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138486 : Fin 149155) 338231
    Elkies28.K28Q029.datum012.translatedRoot Elkies28.K28Q029.datum013.translatedRoot Elkies28.K28Q029.datum014.translatedRoot
    Elkies28.K28Q029.datum012.exponent Elkies28.K28Q029.datum013.exponent Elkies28.K28Q029.datum014.exponent
    Elkies28.K28Q029.datum012.root Elkies28.K28Q029.datum013.root Elkies28.K28Q029.datum014.root
    29029 29030 29031
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum012 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum012 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum013 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum013 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum014 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum014 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29031, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138486) =
      [(29029, 2), (29030, 2), (29031, 2)])

/-- Fully split scalar CSR row 138487, above 338237. -/
theorem row_138487 : ordinaryPi (FullData.A.row (138487 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338237) := ⟨Elkies28.K28Q029.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138487 : Fin 149155) 338237
    Elkies28.K28Q029.datum015.translatedRoot Elkies28.K28Q029.datum016.translatedRoot Elkies28.K28Q029.datum017.translatedRoot
    Elkies28.K28Q029.datum015.exponent Elkies28.K28Q029.datum016.exponent Elkies28.K28Q029.datum017.exponent
    Elkies28.K28Q029.datum015.root Elkies28.K28Q029.datum016.root Elkies28.K28Q029.datum017.root
    29032 29033 29034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum015 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum015 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum016 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum016 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum016 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum017 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum017 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum017 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138487) =
      [(29032, 2), (29033, 2), (29034, 2)])

/-- Fully split scalar CSR row 138488, above 338321. -/
theorem row_138488 : ordinaryPi (FullData.A.row (138488 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338321) := ⟨Elkies28.K28Q029.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138488 : Fin 149155) 338321
    Elkies28.K28Q029.datum024.translatedRoot Elkies28.K28Q029.datum025.translatedRoot Elkies28.K28Q029.datum026.translatedRoot
    Elkies28.K28Q029.datum024.exponent Elkies28.K28Q029.datum025.exponent Elkies28.K28Q029.datum026.exponent
    Elkies28.K28Q029.datum024.root Elkies28.K28Q029.datum025.root Elkies28.K28Q029.datum026.root
    29041 29042 29043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum024 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum024 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum025 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum025 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum026 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum026 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum026 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138488) =
      [(29041, 2), (29042, 2), (29043, 2)])

/-- Fully split scalar CSR row 138489, above 338413. -/
theorem row_138489 : ordinaryPi (FullData.A.row (138489 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338413) := ⟨Elkies28.K28Q029.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138489 : Fin 149155) 338413
    Elkies28.K28Q029.datum031.translatedRoot Elkies28.K28Q029.datum032.translatedRoot Elkies28.K28Q029.datum033.translatedRoot
    Elkies28.K28Q029.datum031.exponent Elkies28.K28Q029.datum032.exponent Elkies28.K28Q029.datum033.exponent
    Elkies28.K28Q029.datum031.root Elkies28.K28Q029.datum032.root Elkies28.K28Q029.datum033.root
    29048 29049 29050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum031 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum031 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum031 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum032 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum032 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum032 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum033 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum033 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum033 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138489) =
      [(29048, 2), (29049, 2), (29050, 2)])

/-- Fully split scalar CSR row 138490, above 338449. -/
theorem row_138490 : ordinaryPi (FullData.A.row (138490 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338449) := ⟨Elkies28.K28Q029.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138490 : Fin 149155) 338449
    Elkies28.K28Q029.datum036.translatedRoot Elkies28.K28Q029.datum037.translatedRoot Elkies28.K28Q029.datum038.translatedRoot
    Elkies28.K28Q029.datum036.exponent Elkies28.K28Q029.datum037.exponent Elkies28.K28Q029.datum038.exponent
    Elkies28.K28Q029.datum036.root Elkies28.K28Q029.datum037.root Elkies28.K28Q029.datum038.root
    29053 29054 29055
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum036 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum036 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum036 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum037 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum037 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum038 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum038 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29055, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138490) =
      [(29053, 2), (29054, 2), (29055, 2)])

/-- Fully split scalar CSR row 138491, above 338461. -/
theorem row_138491 : ordinaryPi (FullData.A.row (138491 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338461) := ⟨Elkies28.K28Q029.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138491 : Fin 149155) 338461
    Elkies28.K28Q029.datum039.translatedRoot Elkies28.K28Q029.datum040.translatedRoot Elkies28.K28Q029.datum041.translatedRoot
    Elkies28.K28Q029.datum039.exponent Elkies28.K28Q029.datum040.exponent Elkies28.K28Q029.datum041.exponent
    Elkies28.K28Q029.datum039.root Elkies28.K28Q029.datum040.root Elkies28.K28Q029.datum041.root
    29056 29057 29058
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum039 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum039 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum040 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum040 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum040 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum041 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum041 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum041 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29058, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138491) =
      [(29056, 2), (29057, 2), (29058, 2)])

/-- Fully split scalar CSR row 138492, above 338473. -/
theorem row_138492 : ordinaryPi (FullData.A.row (138492 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338473) := ⟨Elkies28.K28Q029.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138492 : Fin 149155) 338473
    Elkies28.K28Q029.datum042.translatedRoot Elkies28.K28Q029.datum043.translatedRoot Elkies28.K28Q029.datum044.translatedRoot
    Elkies28.K28Q029.datum042.exponent Elkies28.K28Q029.datum043.exponent Elkies28.K28Q029.datum044.exponent
    Elkies28.K28Q029.datum042.root Elkies28.K28Q029.datum043.root Elkies28.K28Q029.datum044.root
    29059 29060 29061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum042 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum042 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum042 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum043 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum043 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum044 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum044 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum044 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138492) =
      [(29059, 2), (29060, 2), (29061, 2)])

/-- Fully split scalar CSR row 138493, above 338477. -/
theorem row_138493 : ordinaryPi (FullData.A.row (138493 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338477) := ⟨Elkies28.K28Q029.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138493 : Fin 149155) 338477
    Elkies28.K28Q029.datum045.translatedRoot Elkies28.K28Q029.datum046.translatedRoot Elkies28.K28Q029.datum047.translatedRoot
    Elkies28.K28Q029.datum045.exponent Elkies28.K28Q029.datum046.exponent Elkies28.K28Q029.datum047.exponent
    Elkies28.K28Q029.datum045.root Elkies28.K28Q029.datum046.root Elkies28.K28Q029.datum047.root
    29062 29063 29064
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum045 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum045 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum045 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum046 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum046 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum046 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum047 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum047 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29064, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138493) =
      [(29062, 2), (29063, 2), (29064, 2)])

/-- Fully split scalar CSR row 138494, above 338707. -/
theorem row_138494 : ordinaryPi (FullData.A.row (138494 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338707) := ⟨Elkies28.K28Q029.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138494 : Fin 149155) 338707
    Elkies28.K28Q029.datum058.translatedRoot Elkies28.K28Q029.datum059.translatedRoot Elkies28.K28Q029.datum060.translatedRoot
    Elkies28.K28Q029.datum058.exponent Elkies28.K28Q029.datum059.exponent Elkies28.K28Q029.datum060.exponent
    Elkies28.K28Q029.datum058.root Elkies28.K28Q029.datum059.root Elkies28.K28Q029.datum060.root
    29075 29076 29077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum058 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum058 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum059 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum059 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum060 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum060 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum060 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138494) =
      [(29075, 2), (29076, 2), (29077, 2)])

/-- Fully split scalar CSR row 138495, above 338761. -/
theorem row_138495 : ordinaryPi (FullData.A.row (138495 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338761) := ⟨Elkies28.K28Q029.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138495 : Fin 149155) 338761
    Elkies28.K28Q029.datum062.translatedRoot Elkies28.K28Q029.datum063.translatedRoot Elkies28.K28Q029.datum064.translatedRoot
    Elkies28.K28Q029.datum062.exponent Elkies28.K28Q029.datum063.exponent Elkies28.K28Q029.datum064.exponent
    Elkies28.K28Q029.datum062.root Elkies28.K28Q029.datum063.root Elkies28.K28Q029.datum064.root
    29079 29080 29081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum062 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum062 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum062 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum063 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum063 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum064 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum064 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138495) =
      [(29079, 2), (29080, 2), (29081, 2)])

/-- Fully split scalar CSR row 138496, above 338791. -/
theorem row_138496 : ordinaryPi (FullData.A.row (138496 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338791) := ⟨Elkies28.K28Q029.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138496 : Fin 149155) 338791
    Elkies28.K28Q029.datum066.translatedRoot Elkies28.K28Q029.datum067.translatedRoot Elkies28.K28Q029.datum068.translatedRoot
    Elkies28.K28Q029.datum066.exponent Elkies28.K28Q029.datum067.exponent Elkies28.K28Q029.datum068.exponent
    Elkies28.K28Q029.datum066.root Elkies28.K28Q029.datum067.root Elkies28.K28Q029.datum068.root
    29083 29084 29085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum066 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum066 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum067 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum067 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum067 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum068 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum068 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138496) =
      [(29083, 2), (29084, 2), (29085, 2)])

/-- Fully split scalar CSR row 138497, above 338851. -/
theorem row_138497 : ordinaryPi (FullData.A.row (138497 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338851) := ⟨Elkies28.K28Q029.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138497 : Fin 149155) 338851
    Elkies28.K28Q029.datum071.translatedRoot Elkies28.K28Q029.datum072.translatedRoot Elkies28.K28Q029.datum073.translatedRoot
    Elkies28.K28Q029.datum071.exponent Elkies28.K28Q029.datum072.exponent Elkies28.K28Q029.datum073.exponent
    Elkies28.K28Q029.datum071.root Elkies28.K28Q029.datum072.root Elkies28.K28Q029.datum073.root
    29088 29089 29090
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum071 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum071 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum071 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum072 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum072 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum072 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum073 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum073 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum073 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29090, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138497) =
      [(29088, 2), (29089, 2), (29090, 2)])

/-- Fully split scalar CSR row 138498, above 338857. -/
theorem row_138498 : ordinaryPi (FullData.A.row (138498 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 338857) := ⟨Elkies28.K28Q029.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138498 : Fin 149155) 338857
    Elkies28.K28Q029.datum074.translatedRoot Elkies28.K28Q029.datum075.translatedRoot Elkies28.K28Q029.datum076.translatedRoot
    Elkies28.K28Q029.datum074.exponent Elkies28.K28Q029.datum075.exponent Elkies28.K28Q029.datum076.exponent
    Elkies28.K28Q029.datum074.root Elkies28.K28Q029.datum075.root Elkies28.K28Q029.datum076.root
    29091 29092 29093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum074 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum074 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum074 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum075 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum075 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum075 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum076 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum076 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138498) =
      [(29091, 2), (29092, 2), (29093, 2)])

/-- Fully split scalar CSR row 138499, above 339023. -/
theorem row_138499 : ordinaryPi (FullData.A.row (138499 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 339023) := ⟨Elkies28.K28Q029.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138499 : Fin 149155) 339023
    Elkies28.K28Q029.datum080.translatedRoot Elkies28.K28Q029.datum081.translatedRoot Elkies28.K28Q029.datum082.translatedRoot
    Elkies28.K28Q029.datum080.exponent Elkies28.K28Q029.datum081.exponent Elkies28.K28Q029.datum082.exponent
    Elkies28.K28Q029.datum080.root Elkies28.K28Q029.datum081.root Elkies28.K28Q029.datum082.root
    29097 29098 29099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum080 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum080 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum081 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum081 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum082 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum082 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum082 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138499) =
      [(29097, 2), (29098, 2), (29099, 2)])

/-- Fully split scalar CSR row 138500, above 339103. -/
theorem row_138500 : ordinaryPi (FullData.A.row (138500 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 339103) := ⟨Elkies28.K28Q029.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138500 : Fin 149155) 339103
    Elkies28.K28Q029.datum085.translatedRoot Elkies28.K28Q029.datum086.translatedRoot Elkies28.K28Q029.datum087.translatedRoot
    Elkies28.K28Q029.datum085.exponent Elkies28.K28Q029.datum086.exponent Elkies28.K28Q029.datum087.exponent
    Elkies28.K28Q029.datum085.root Elkies28.K28Q029.datum086.root Elkies28.K28Q029.datum087.root
    29102 29103 29104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum085 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum085 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum086 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum086 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum086 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum087 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum087 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum087 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138500) =
      [(29102, 2), (29103, 2), (29104, 2)])

/-- Fully split scalar CSR row 138501, above 339211. -/
theorem row_138501 : ordinaryPi (FullData.A.row (138501 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 339211) := ⟨Elkies28.K28Q029.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138501 : Fin 149155) 339211
    Elkies28.K28Q029.datum094.translatedRoot Elkies28.K28Q029.datum095.translatedRoot Elkies28.K28Q029.datum096.translatedRoot
    Elkies28.K28Q029.datum094.exponent Elkies28.K28Q029.datum095.exponent Elkies28.K28Q029.datum096.exponent
    Elkies28.K28Q029.datum094.root Elkies28.K28Q029.datum095.root Elkies28.K28Q029.datum096.root
    29111 29112 29113
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum094 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum094 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum094 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum095 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum095 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum096 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum096 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29113, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138501) =
      [(29111, 2), (29112, 2), (29113, 2)])

/-- Fully split scalar CSR row 138502, above 339223. -/
theorem row_138502 : ordinaryPi (FullData.A.row (138502 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 339223) := ⟨Elkies28.K28Q029.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138502 : Fin 149155) 339223
    Elkies28.K28Q029.datum097.translatedRoot Elkies28.K28Q029.datum098.translatedRoot Elkies28.K28Q029.datum099.translatedRoot
    Elkies28.K28Q029.datum097.exponent Elkies28.K28Q029.datum098.exponent Elkies28.K28Q029.datum099.exponent
    Elkies28.K28Q029.datum097.root Elkies28.K28Q029.datum098.root Elkies28.K28Q029.datum099.root
    29114 29115 29116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum097 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum097 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum098 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum098 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum098 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum099 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum099 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum099 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138502) =
      [(29114, 2), (29115, 2), (29116, 2)])

/-- Fully split scalar CSR row 138503, above 339341. -/
theorem row_138503 : ordinaryPi (FullData.A.row (138503 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 339341) := ⟨Elkies28.K28Q029.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138503 : Fin 149155) 339341
    Elkies28.K28Q029.datum106.translatedRoot Elkies28.K28Q029.datum107.translatedRoot Elkies28.K28Q029.datum108.translatedRoot
    Elkies28.K28Q029.datum106.exponent Elkies28.K28Q029.datum107.exponent Elkies28.K28Q029.datum108.exponent
    Elkies28.K28Q029.datum106.root Elkies28.K28Q029.datum107.root Elkies28.K28Q029.datum108.root
    29123 29124 29125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum106 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum106 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum106 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum107 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum107 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum107 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum108 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum108 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum108 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138503) =
      [(29123, 2), (29124, 2), (29125, 2)])

/-- Fully split scalar CSR row 138504, above 339433. -/
theorem row_138504 : ordinaryPi (FullData.A.row (138504 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 339433) := ⟨Elkies28.K28Q029.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138504 : Fin 149155) 339433
    Elkies28.K28Q029.datum110.translatedRoot Elkies28.K28Q029.datum111.translatedRoot Elkies28.K28Q029.datum112.translatedRoot
    Elkies28.K28Q029.datum110.exponent Elkies28.K28Q029.datum111.exponent Elkies28.K28Q029.datum112.exponent
    Elkies28.K28Q029.datum110.root Elkies28.K28Q029.datum111.root Elkies28.K28Q029.datum112.root
    29127 29128 29129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum110 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum110 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum111 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum111 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum111 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum112 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum112 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum112 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138504) =
      [(29127, 2), (29128, 2), (29129, 2)])

/-- Fully split scalar CSR row 138505, above 339649. -/
theorem row_138505 : ordinaryPi (FullData.A.row (138505 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 339649) := ⟨Elkies28.K28Q029.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138505 : Fin 149155) 339649
    Elkies28.K28Q029.datum120.translatedRoot Elkies28.K28Q029.datum121.translatedRoot Elkies28.K28Q029.datum122.translatedRoot
    Elkies28.K28Q029.datum120.exponent Elkies28.K28Q029.datum121.exponent Elkies28.K28Q029.datum122.exponent
    Elkies28.K28Q029.datum120.root Elkies28.K28Q029.datum121.root Elkies28.K28Q029.datum122.root
    29137 29138 29139
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum120 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum120 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum121 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum121 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum122 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum122 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29139, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138505) =
      [(29137, 2), (29138, 2), (29139, 2)])

/-- Fully split scalar CSR row 138506, above 339749. -/
theorem row_138506 : ordinaryPi (FullData.A.row (138506 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 339749) := ⟨Elkies28.K28Q029.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138506 : Fin 149155) 339749
    Elkies28.K28Q029.datum127.translatedRoot Elkies28.K28Q029.datum128.translatedRoot Elkies28.K28Q029.datum129.translatedRoot
    Elkies28.K28Q029.datum127.exponent Elkies28.K28Q029.datum128.exponent Elkies28.K28Q029.datum129.exponent
    Elkies28.K28Q029.datum127.root Elkies28.K28Q029.datum128.root Elkies28.K28Q029.datum129.root
    29144 29145 29146
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum127 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum127 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum128 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum128 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum129 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum129 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29146, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138506) =
      [(29144, 2), (29145, 2), (29146, 2)])

/-- Fully split scalar CSR row 138507, above 339817. -/
theorem row_138507 : ordinaryPi (FullData.A.row (138507 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 339817) := ⟨Elkies28.K28Q029.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138507 : Fin 149155) 339817
    Elkies28.K28Q029.datum135.translatedRoot Elkies28.K28Q029.datum136.translatedRoot Elkies28.K28Q029.datum137.translatedRoot
    Elkies28.K28Q029.datum135.exponent Elkies28.K28Q029.datum136.exponent Elkies28.K28Q029.datum137.exponent
    Elkies28.K28Q029.datum135.root Elkies28.K28Q029.datum136.root Elkies28.K28Q029.datum137.root
    29152 29153 29154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum135 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum135 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum135 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum136 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum136 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum137 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum137 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138507) =
      [(29152, 2), (29153, 2), (29154, 2)])

/-- Fully split scalar CSR row 138508, above 339827. -/
theorem row_138508 : ordinaryPi (FullData.A.row (138508 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 339827) := ⟨Elkies28.K28Q029.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138508 : Fin 149155) 339827
    Elkies28.K28Q029.datum139.translatedRoot Elkies28.K28Q029.datum140.translatedRoot Elkies28.K28Q029.datum141.translatedRoot
    Elkies28.K28Q029.datum139.exponent Elkies28.K28Q029.datum140.exponent Elkies28.K28Q029.datum141.exponent
    Elkies28.K28Q029.datum139.root Elkies28.K28Q029.datum140.root Elkies28.K28Q029.datum141.root
    29156 29157 29158
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum139 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum139 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum139 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum140 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum140 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum141 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum141 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29158, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138508) =
      [(29156, 2), (29157, 2), (29158, 2)])

/-- Fully split scalar CSR row 138509, above 339887. -/
theorem row_138509 : ordinaryPi (FullData.A.row (138509 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 339887) := ⟨Elkies28.K28Q029.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138509 : Fin 149155) 339887
    Elkies28.K28Q029.datum144.translatedRoot Elkies28.K28Q029.datum145.translatedRoot Elkies28.K28Q029.datum146.translatedRoot
    Elkies28.K28Q029.datum144.exponent Elkies28.K28Q029.datum145.exponent Elkies28.K28Q029.datum146.exponent
    Elkies28.K28Q029.datum144.root Elkies28.K28Q029.datum145.root Elkies28.K28Q029.datum146.root
    29161 29162 29163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum144 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum144 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum144 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum145 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum145 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum145 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum146 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum146 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138509) =
      [(29161, 2), (29162, 2), (29163, 2)])

/-- Fully split scalar CSR row 138510, above 339907. -/
theorem row_138510 : ordinaryPi (FullData.A.row (138510 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 339907) := ⟨Elkies28.K28Q029.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138510 : Fin 149155) 339907
    Elkies28.K28Q029.datum147.translatedRoot Elkies28.K28Q029.datum148.translatedRoot Elkies28.K28Q029.datum149.translatedRoot
    Elkies28.K28Q029.datum147.exponent Elkies28.K28Q029.datum148.exponent Elkies28.K28Q029.datum149.exponent
    Elkies28.K28Q029.datum147.root Elkies28.K28Q029.datum148.root Elkies28.K28Q029.datum149.root
    29164 29165 29166
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum147 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum147 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum148 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum148 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum149 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum149 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29166, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138510) =
      [(29164, 2), (29165, 2), (29166, 2)])

/-- Fully split scalar CSR row 138511, above 339991. -/
theorem row_138511 : ordinaryPi (FullData.A.row (138511 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 339991) := ⟨Elkies28.K28Q029.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138511 : Fin 149155) 339991
    Elkies28.K28Q029.datum151.translatedRoot Elkies28.K28Q029.datum152.translatedRoot Elkies28.K28Q029.datum153.translatedRoot
    Elkies28.K28Q029.datum151.exponent Elkies28.K28Q029.datum152.exponent Elkies28.K28Q029.datum153.exponent
    Elkies28.K28Q029.datum151.root Elkies28.K28Q029.datum152.root Elkies28.K28Q029.datum153.root
    29168 29169 29170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum151 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum151 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum151 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum152 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum152 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum152 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum153 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum153 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum153 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138511) =
      [(29168, 2), (29169, 2), (29170, 2)])

/-- Fully split scalar CSR row 138512, above 340031. -/
theorem row_138512 : ordinaryPi (FullData.A.row (138512 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 340031) := ⟨Elkies28.K28Q029.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138512 : Fin 149155) 340031
    Elkies28.K28Q029.datum155.translatedRoot Elkies28.K28Q029.datum156.translatedRoot Elkies28.K28Q029.datum157.translatedRoot
    Elkies28.K28Q029.datum155.exponent Elkies28.K28Q029.datum156.exponent Elkies28.K28Q029.datum157.exponent
    Elkies28.K28Q029.datum155.root Elkies28.K28Q029.datum156.root Elkies28.K28Q029.datum157.root
    29172 29173 29174
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum155 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum155 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum156 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum156 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum156 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum157 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum157 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum157 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29174, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138512) =
      [(29172, 2), (29173, 2), (29174, 2)])

/-- Fully split scalar CSR row 138513, above 340267. -/
theorem row_138513 : ordinaryPi (FullData.A.row (138513 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 340267) := ⟨Elkies28.K28Q029.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138513 : Fin 149155) 340267
    Elkies28.K28Q029.datum167.translatedRoot Elkies28.K28Q029.datum168.translatedRoot Elkies28.K28Q029.datum169.translatedRoot
    Elkies28.K28Q029.datum167.exponent Elkies28.K28Q029.datum168.exponent Elkies28.K28Q029.datum169.exponent
    Elkies28.K28Q029.datum167.root Elkies28.K28Q029.datum168.root Elkies28.K28Q029.datum169.root
    29184 29185 29186
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum167 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum167 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum167 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum168 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum168 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum168 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum169 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum169 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum169 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29186, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138513) =
      [(29184, 2), (29185, 2), (29186, 2)])

/-- Fully split scalar CSR row 138514, above 340381. -/
theorem row_138514 : ordinaryPi (FullData.A.row (138514 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 340381) := ⟨Elkies28.K28Q029.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138514 : Fin 149155) 340381
    Elkies28.K28Q029.datum174.translatedRoot Elkies28.K28Q029.datum175.translatedRoot Elkies28.K28Q029.datum176.translatedRoot
    Elkies28.K28Q029.datum174.exponent Elkies28.K28Q029.datum175.exponent Elkies28.K28Q029.datum176.exponent
    Elkies28.K28Q029.datum174.root Elkies28.K28Q029.datum175.root Elkies28.K28Q029.datum176.root
    29191 29192 29193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum174 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum174 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum175 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum175 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum176 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum176 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138514) =
      [(29191, 2), (29192, 2), (29193, 2)])

/-- Fully split scalar CSR row 138515, above 340447. -/
theorem row_138515 : ordinaryPi (FullData.A.row (138515 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 340447) := ⟨Elkies28.K28Q029.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138515 : Fin 149155) 340447
    Elkies28.K28Q029.datum180.translatedRoot Elkies28.K28Q029.datum181.translatedRoot Elkies28.K28Q029.datum182.translatedRoot
    Elkies28.K28Q029.datum180.exponent Elkies28.K28Q029.datum181.exponent Elkies28.K28Q029.datum182.exponent
    Elkies28.K28Q029.datum180.root Elkies28.K28Q029.datum181.root Elkies28.K28Q029.datum182.root
    29197 29198 29199
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum180 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum180 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum181 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum181 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum182 ∈ Elkies28.K28C145.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum182 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29199, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138515) =
      [(29197, 2), (29198, 2), (29199, 2)])

/-- Fully split scalar CSR row 138516, above 340481. -/
theorem row_138516 : ordinaryPi (FullData.A.row (138516 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 340481) := ⟨Elkies28.K28Q029.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138516 : Fin 149155) 340481
    Elkies28.K28Q029.datum184.translatedRoot Elkies28.K28Q029.datum185.translatedRoot Elkies28.K28Q029.datum186.translatedRoot
    Elkies28.K28Q029.datum184.exponent Elkies28.K28Q029.datum185.exponent Elkies28.K28Q029.datum186.exponent
    Elkies28.K28Q029.datum184.root Elkies28.K28Q029.datum185.root Elkies28.K28Q029.datum186.root
    29201 29202 29203
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum184 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum184 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum184 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum185 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum185 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum185 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum186 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum186 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum186 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29203, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138516) =
      [(29201, 2), (29202, 2), (29203, 2)])

/-- Fully split scalar CSR row 138517, above 340757. -/
theorem row_138517 : ordinaryPi (FullData.A.row (138517 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 340757) := ⟨Elkies28.K28Q029.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138517 : Fin 149155) 340757
    Elkies28.K28Q029.datum197.translatedRoot Elkies28.K28Q029.datum198.translatedRoot Elkies28.K28Q029.datum199.translatedRoot
    Elkies28.K28Q029.datum197.exponent Elkies28.K28Q029.datum198.exponent Elkies28.K28Q029.datum199.exponent
    Elkies28.K28Q029.datum197.root Elkies28.K28Q029.datum198.root Elkies28.K28Q029.datum199.root
    29214 29215 29216
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum197 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum197 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum197 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum198 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum198 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum198 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum199 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum199 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29216, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138517) =
      [(29214, 2), (29215, 2), (29216, 2)])

/-- Fully split scalar CSR row 138518, above 340793. -/
theorem row_138518 : ordinaryPi (FullData.A.row (138518 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 340793) := ⟨Elkies28.K28Q029.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138518 : Fin 149155) 340793
    Elkies28.K28Q029.datum203.translatedRoot Elkies28.K28Q029.datum204.translatedRoot Elkies28.K28Q029.datum205.translatedRoot
    Elkies28.K28Q029.datum203.exponent Elkies28.K28Q029.datum204.exponent Elkies28.K28Q029.datum205.exponent
    Elkies28.K28Q029.datum203.root Elkies28.K28Q029.datum204.root Elkies28.K28Q029.datum205.root
    29220 29221 29222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum203 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum203 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum203 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum204 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum204 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum204 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum205 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum205 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum205 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138518) =
      [(29220, 2), (29221, 2), (29222, 2)])

/-- Fully split scalar CSR row 138519, above 340811. -/
theorem row_138519 : ordinaryPi (FullData.A.row (138519 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 340811) := ⟨Elkies28.K28Q029.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138519 : Fin 149155) 340811
    Elkies28.K28Q029.datum206.translatedRoot Elkies28.K28Q029.datum207.translatedRoot Elkies28.K28Q029.datum208.translatedRoot
    Elkies28.K28Q029.datum206.exponent Elkies28.K28Q029.datum207.exponent Elkies28.K28Q029.datum208.exponent
    Elkies28.K28Q029.datum206.root Elkies28.K28Q029.datum207.root Elkies28.K28Q029.datum208.root
    29223 29224 29225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum206 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum206 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum207 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum207 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum208 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum208 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum208 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138519) =
      [(29223, 2), (29224, 2), (29225, 2)])

/-- Fully split scalar CSR row 138520, above 340903. -/
theorem row_138520 : ordinaryPi (FullData.A.row (138520 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 340903) := ⟨Elkies28.K28Q029.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138520 : Fin 149155) 340903
    Elkies28.K28Q029.datum212.translatedRoot Elkies28.K28Q029.datum213.translatedRoot Elkies28.K28Q029.datum214.translatedRoot
    Elkies28.K28Q029.datum212.exponent Elkies28.K28Q029.datum213.exponent Elkies28.K28Q029.datum214.exponent
    Elkies28.K28Q029.datum212.root Elkies28.K28Q029.datum213.root Elkies28.K28Q029.datum214.root
    29229 29230 29231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum212 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum212 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum213 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum213 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum214 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum214 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138520) =
      [(29229, 2), (29230, 2), (29231, 2)])

/-- Fully split scalar CSR row 138521, above 340931. -/
theorem row_138521 : ordinaryPi (FullData.A.row (138521 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 340931) := ⟨Elkies28.K28Q029.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138521 : Fin 149155) 340931
    Elkies28.K28Q029.datum217.translatedRoot Elkies28.K28Q029.datum218.translatedRoot Elkies28.K28Q029.datum219.translatedRoot
    Elkies28.K28Q029.datum217.exponent Elkies28.K28Q029.datum218.exponent Elkies28.K28Q029.datum219.exponent
    Elkies28.K28Q029.datum217.root Elkies28.K28Q029.datum218.root Elkies28.K28Q029.datum219.root
    29234 29235 29236
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum217 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum217 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum218 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum218 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum219 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum219 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum219 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29236, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138521) =
      [(29234, 2), (29235, 2), (29236, 2)])

/-- Fully split scalar CSR row 138522, above 340937. -/
theorem row_138522 : ordinaryPi (FullData.A.row (138522 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 340937) := ⟨Elkies28.K28Q029.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138522 : Fin 149155) 340937
    Elkies28.K28Q029.datum220.translatedRoot Elkies28.K28Q029.datum221.translatedRoot Elkies28.K28Q029.datum222.translatedRoot
    Elkies28.K28Q029.datum220.exponent Elkies28.K28Q029.datum221.exponent Elkies28.K28Q029.datum222.exponent
    Elkies28.K28Q029.datum220.root Elkies28.K28Q029.datum221.root Elkies28.K28Q029.datum222.root
    29237 29238 29239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum220 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum220 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum220 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum221 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum221 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum222 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum222 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138522) =
      [(29237, 2), (29238, 2), (29239, 2)])

/-- Fully split scalar CSR row 138523, above 341057. -/
theorem row_138523 : ordinaryPi (FullData.A.row (138523 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341057) := ⟨Elkies28.K28Q029.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138523 : Fin 149155) 341057
    Elkies28.K28Q029.datum226.translatedRoot Elkies28.K28Q029.datum227.translatedRoot Elkies28.K28Q029.datum228.translatedRoot
    Elkies28.K28Q029.datum226.exponent Elkies28.K28Q029.datum227.exponent Elkies28.K28Q029.datum228.exponent
    Elkies28.K28Q029.datum226.root Elkies28.K28Q029.datum227.root Elkies28.K28Q029.datum228.root
    29243 29244 29245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum226 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum226 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum226 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum227 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum227 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum227 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum228 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum228 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138523) =
      [(29243, 2), (29244, 2), (29245, 2)])

/-- Fully split scalar CSR row 138524, above 341083. -/
theorem row_138524 : ordinaryPi (FullData.A.row (138524 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341083) := ⟨Elkies28.K28Q029.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138524 : Fin 149155) 341083
    Elkies28.K28Q029.datum230.translatedRoot Elkies28.K28Q029.datum231.translatedRoot Elkies28.K28Q029.datum232.translatedRoot
    Elkies28.K28Q029.datum230.exponent Elkies28.K28Q029.datum231.exponent Elkies28.K28Q029.datum232.exponent
    Elkies28.K28Q029.datum230.root Elkies28.K28Q029.datum231.root Elkies28.K28Q029.datum232.root
    29247 29248 29249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum230 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum230 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum230 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum231 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum231 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum231 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum232 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum232 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum232 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138524) =
      [(29247, 2), (29248, 2), (29249, 2)])

/-- Fully split scalar CSR row 138525, above 341281. -/
theorem row_138525 : ordinaryPi (FullData.A.row (138525 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341281) := ⟨Elkies28.K28Q029.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138525 : Fin 149155) 341281
    Elkies28.K28Q029.datum239.translatedRoot Elkies28.K28Q029.datum240.translatedRoot Elkies28.K28Q029.datum241.translatedRoot
    Elkies28.K28Q029.datum239.exponent Elkies28.K28Q029.datum240.exponent Elkies28.K28Q029.datum241.exponent
    Elkies28.K28Q029.datum239.root Elkies28.K28Q029.datum240.root Elkies28.K28Q029.datum241.root
    29256 29257 29258
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum239 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum239 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum239 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum240 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum240 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum240 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum241 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum241 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum241 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29258, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138525) =
      [(29256, 2), (29257, 2), (29258, 2)])

/-- Fully split scalar CSR row 138526, above 341321. -/
theorem row_138526 : ordinaryPi (FullData.A.row (138526 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341321) := ⟨Elkies28.K28Q029.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138526 : Fin 149155) 341321
    Elkies28.K28Q029.datum244.translatedRoot Elkies28.K28Q029.datum245.translatedRoot Elkies28.K28Q029.datum246.translatedRoot
    Elkies28.K28Q029.datum244.exponent Elkies28.K28Q029.datum245.exponent Elkies28.K28Q029.datum246.exponent
    Elkies28.K28Q029.datum244.root Elkies28.K28Q029.datum245.root Elkies28.K28Q029.datum246.root
    29261 29262 29263
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum244 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum244 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum245 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum245 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum246 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum246 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29263, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138526) =
      [(29261, 2), (29262, 2), (29263, 2)])

/-- Fully split scalar CSR row 138527, above 341333. -/
theorem row_138527 : ordinaryPi (FullData.A.row (138527 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341333) := ⟨Elkies28.K28Q029.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138527 : Fin 149155) 341333
    Elkies28.K28Q029.datum247.translatedRoot Elkies28.K28Q029.datum248.translatedRoot Elkies28.K28Q029.datum249.translatedRoot
    Elkies28.K28Q029.datum247.exponent Elkies28.K28Q029.datum248.exponent Elkies28.K28Q029.datum249.exponent
    Elkies28.K28Q029.datum247.root Elkies28.K28Q029.datum248.root Elkies28.K28Q029.datum249.root
    29264 29265 29266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum247 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum247 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum247 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum248 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum248 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum248 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum249 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum249 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum249 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138527) =
      [(29264, 2), (29265, 2), (29266, 2)])

/-- Fully split scalar CSR row 138528, above 341423. -/
theorem row_138528 : ordinaryPi (FullData.A.row (138528 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341423) := ⟨Elkies28.K28Q029.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138528 : Fin 149155) 341423
    Elkies28.K28Q029.datum251.translatedRoot Elkies28.K28Q029.datum252.translatedRoot Elkies28.K28Q029.datum253.translatedRoot
    Elkies28.K28Q029.datum251.exponent Elkies28.K28Q029.datum252.exponent Elkies28.K28Q029.datum253.exponent
    Elkies28.K28Q029.datum251.root Elkies28.K28Q029.datum252.root Elkies28.K28Q029.datum253.root
    29268 29269 29270
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum251 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum251 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum252 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum252 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum253 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum253 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29270, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138528) =
      [(29268, 2), (29269, 2), (29270, 2)])

/-- Fully split scalar CSR row 138529, above 341443. -/
theorem row_138529 : ordinaryPi (FullData.A.row (138529 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341443) := ⟨Elkies28.K28Q029.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138529 : Fin 149155) 341443
    Elkies28.K28Q029.datum254.translatedRoot Elkies28.K28Q029.datum255.translatedRoot Elkies28.K28Q029.datum256.translatedRoot
    Elkies28.K28Q029.datum254.exponent Elkies28.K28Q029.datum255.exponent Elkies28.K28Q029.datum256.exponent
    Elkies28.K28Q029.datum254.root Elkies28.K28Q029.datum255.root Elkies28.K28Q029.datum256.root
    29271 29272 29273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum254 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum254 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum255 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum255 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum256 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum256 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138529) =
      [(29271, 2), (29272, 2), (29273, 2)])

/-- Fully split scalar CSR row 138530, above 341447. -/
theorem row_138530 : ordinaryPi (FullData.A.row (138530 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341447) := ⟨Elkies28.K28Q029.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138530 : Fin 149155) 341447
    Elkies28.K28Q029.datum257.translatedRoot Elkies28.K28Q029.datum258.translatedRoot Elkies28.K28Q029.datum259.translatedRoot
    Elkies28.K28Q029.datum257.exponent Elkies28.K28Q029.datum258.exponent Elkies28.K28Q029.datum259.exponent
    Elkies28.K28Q029.datum257.root Elkies28.K28Q029.datum258.root Elkies28.K28Q029.datum259.root
    29274 29275 29276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum257 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum257 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum258 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum258 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum259 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum259 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum259 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138530) =
      [(29274, 2), (29275, 2), (29276, 2)])

/-- Fully split scalar CSR row 138531, above 341521. -/
theorem row_138531 : ordinaryPi (FullData.A.row (138531 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341521) := ⟨Elkies28.K28Q029.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138531 : Fin 149155) 341521
    Elkies28.K28Q029.datum263.translatedRoot Elkies28.K28Q029.datum264.translatedRoot Elkies28.K28Q029.datum265.translatedRoot
    Elkies28.K28Q029.datum263.exponent Elkies28.K28Q029.datum264.exponent Elkies28.K28Q029.datum265.exponent
    Elkies28.K28Q029.datum263.root Elkies28.K28Q029.datum264.root Elkies28.K28Q029.datum265.root
    29280 29281 29282
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum263 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum263 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum263 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum264 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum264 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum265 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum265 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29282, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138531) =
      [(29280, 2), (29281, 2), (29282, 2)])

/-- Fully split scalar CSR row 138532, above 341597. -/
theorem row_138532 : ordinaryPi (FullData.A.row (138532 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341597) := ⟨Elkies28.K28Q029.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138532 : Fin 149155) 341597
    Elkies28.K28Q029.datum268.translatedRoot Elkies28.K28Q029.datum269.translatedRoot Elkies28.K28Q029.datum270.translatedRoot
    Elkies28.K28Q029.datum268.exponent Elkies28.K28Q029.datum269.exponent Elkies28.K28Q029.datum270.exponent
    Elkies28.K28Q029.datum268.root Elkies28.K28Q029.datum269.root Elkies28.K28Q029.datum270.root
    29285 29286 29287
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum268 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum268 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum269 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum269 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum270 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum270 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum270 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29287, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138532) =
      [(29285, 2), (29286, 2), (29287, 2)])

/-- Fully split scalar CSR row 138533, above 341603. -/
theorem row_138533 : ordinaryPi (FullData.A.row (138533 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341603) := ⟨Elkies28.K28Q029.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138533 : Fin 149155) 341603
    Elkies28.K28Q029.datum271.translatedRoot Elkies28.K28Q029.datum272.translatedRoot Elkies28.K28Q029.datum273.translatedRoot
    Elkies28.K28Q029.datum271.exponent Elkies28.K28Q029.datum272.exponent Elkies28.K28Q029.datum273.exponent
    Elkies28.K28Q029.datum271.root Elkies28.K28Q029.datum272.root Elkies28.K28Q029.datum273.root
    29288 29289 29290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum271 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum271 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum272 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum272 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum273 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum273 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138533) =
      [(29288, 2), (29289, 2), (29290, 2)])

/-- Fully split scalar CSR row 138534, above 341743. -/
theorem row_138534 : ordinaryPi (FullData.A.row (138534 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341743) := ⟨Elkies28.K28Q029.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138534 : Fin 149155) 341743
    Elkies28.K28Q029.datum277.translatedRoot Elkies28.K28Q029.datum278.translatedRoot Elkies28.K28Q029.datum279.translatedRoot
    Elkies28.K28Q029.datum277.exponent Elkies28.K28Q029.datum278.exponent Elkies28.K28Q029.datum279.exponent
    Elkies28.K28Q029.datum277.root Elkies28.K28Q029.datum278.root Elkies28.K28Q029.datum279.root
    29294 29295 29296
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum277 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum277 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum278 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum278 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum279 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum279 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29296, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138534) =
      [(29294, 2), (29295, 2), (29296, 2)])

/-- Fully split scalar CSR row 138535, above 341749. -/
theorem row_138535 : ordinaryPi (FullData.A.row (138535 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341749) := ⟨Elkies28.K28Q029.datum280.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138535 : Fin 149155) 341749
    Elkies28.K28Q029.datum280.translatedRoot Elkies28.K28Q029.datum281.translatedRoot Elkies28.K28Q029.datum282.translatedRoot
    Elkies28.K28Q029.datum280.exponent Elkies28.K28Q029.datum281.exponent Elkies28.K28Q029.datum282.exponent
    Elkies28.K28Q029.datum280.root Elkies28.K28Q029.datum281.root Elkies28.K28Q029.datum282.root
    29297 29298 29299
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum280 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum280 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum280 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum281 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum281 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum281 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum282 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum282 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum282 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29299, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138535) =
      [(29297, 2), (29298, 2), (29299, 2)])

/-- Fully split scalar CSR row 138536, above 341813. -/
theorem row_138536 : ordinaryPi (FullData.A.row (138536 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341813) := ⟨Elkies28.K28Q029.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138536 : Fin 149155) 341813
    Elkies28.K28Q029.datum284.translatedRoot Elkies28.K28Q029.datum285.translatedRoot Elkies28.K28Q029.datum286.translatedRoot
    Elkies28.K28Q029.datum284.exponent Elkies28.K28Q029.datum285.exponent Elkies28.K28Q029.datum286.exponent
    Elkies28.K28Q029.datum284.root Elkies28.K28Q029.datum285.root Elkies28.K28Q029.datum286.root
    29301 29302 29303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum284 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum284 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum285 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum285 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum285 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum286 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum286 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum286 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138536) =
      [(29301, 2), (29302, 2), (29303, 2)])

/-- Fully split scalar CSR row 138537, above 341947. -/
theorem row_138537 : ordinaryPi (FullData.A.row (138537 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 341947) := ⟨Elkies28.K28Q029.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138537 : Fin 149155) 341947
    Elkies28.K28Q029.datum291.translatedRoot Elkies28.K28Q029.datum292.translatedRoot Elkies28.K28Q029.datum293.translatedRoot
    Elkies28.K28Q029.datum291.exponent Elkies28.K28Q029.datum292.exponent Elkies28.K28Q029.datum293.exponent
    Elkies28.K28Q029.datum291.root Elkies28.K28Q029.datum292.root Elkies28.K28Q029.datum293.root
    29308 29309 29310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum291 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum291 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum292 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum292 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum293 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum293 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138537) =
      [(29308, 2), (29309, 2), (29310, 2)])

/-- Fully split scalar CSR row 138538, above 342061. -/
theorem row_138538 : ordinaryPi (FullData.A.row (138538 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342061) := ⟨Elkies28.K28Q029.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138538 : Fin 149155) 342061
    Elkies28.K28Q029.datum301.translatedRoot Elkies28.K28Q029.datum302.translatedRoot Elkies28.K28Q029.datum303.translatedRoot
    Elkies28.K28Q029.datum301.exponent Elkies28.K28Q029.datum302.exponent Elkies28.K28Q029.datum303.exponent
    Elkies28.K28Q029.datum301.root Elkies28.K28Q029.datum302.root Elkies28.K28Q029.datum303.root
    29318 29319 29320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum301 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum301 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum302 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum302 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum302 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum303 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum303 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138538) =
      [(29318, 2), (29319, 2), (29320, 2)])

/-- Fully split scalar CSR row 138539, above 342071. -/
theorem row_138539 : ordinaryPi (FullData.A.row (138539 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342071) := ⟨Elkies28.K28Q029.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138539 : Fin 149155) 342071
    Elkies28.K28Q029.datum304.translatedRoot Elkies28.K28Q029.datum305.translatedRoot Elkies28.K28Q029.datum306.translatedRoot
    Elkies28.K28Q029.datum304.exponent Elkies28.K28Q029.datum305.exponent Elkies28.K28Q029.datum306.exponent
    Elkies28.K28Q029.datum304.root Elkies28.K28Q029.datum305.root Elkies28.K28Q029.datum306.root
    29321 29322 29323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum304 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum304 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum305 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum305 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum306 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum306 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138539) =
      [(29321, 2), (29322, 2), (29323, 2)])

/-- Fully split scalar CSR row 138540, above 342101. -/
theorem row_138540 : ordinaryPi (FullData.A.row (138540 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342101) := ⟨Elkies28.K28Q029.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138540 : Fin 149155) 342101
    Elkies28.K28Q029.datum308.translatedRoot Elkies28.K28Q029.datum309.translatedRoot Elkies28.K28Q029.datum310.translatedRoot
    Elkies28.K28Q029.datum308.exponent Elkies28.K28Q029.datum309.exponent Elkies28.K28Q029.datum310.exponent
    Elkies28.K28Q029.datum308.root Elkies28.K28Q029.datum309.root Elkies28.K28Q029.datum310.root
    29325 29326 29327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum308 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum308 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum309 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum309 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum310 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum310 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum310 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138540) =
      [(29325, 2), (29326, 2), (29327, 2)])

/-- Fully split scalar CSR row 138541, above 342179. -/
theorem row_138541 : ordinaryPi (FullData.A.row (138541 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342179) := ⟨Elkies28.K28Q029.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138541 : Fin 149155) 342179
    Elkies28.K28Q029.datum311.translatedRoot Elkies28.K28Q029.datum312.translatedRoot Elkies28.K28Q029.datum313.translatedRoot
    Elkies28.K28Q029.datum311.exponent Elkies28.K28Q029.datum312.exponent Elkies28.K28Q029.datum313.exponent
    Elkies28.K28Q029.datum311.root Elkies28.K28Q029.datum312.root Elkies28.K28Q029.datum313.root
    29328 29329 29330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum311 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum311 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum311 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum312 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum312 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum312 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum313 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum313 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum313 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138541) =
      [(29328, 2), (29329, 2), (29330, 2)])

/-- Fully split scalar CSR row 138542, above 342211. -/
theorem row_138542 : ordinaryPi (FullData.A.row (138542 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342211) := ⟨Elkies28.K28Q029.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138542 : Fin 149155) 342211
    Elkies28.K28Q029.datum315.translatedRoot Elkies28.K28Q029.datum316.translatedRoot Elkies28.K28Q029.datum317.translatedRoot
    Elkies28.K28Q029.datum315.exponent Elkies28.K28Q029.datum316.exponent Elkies28.K28Q029.datum317.exponent
    Elkies28.K28Q029.datum315.root Elkies28.K28Q029.datum316.root Elkies28.K28Q029.datum317.root
    29332 29333 29334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum315 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum315 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum316 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum316 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum316 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum317 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum317 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138542) =
      [(29332, 2), (29333, 2), (29334, 2)])

/-- Fully split scalar CSR row 138543, above 342299. -/
theorem row_138543 : ordinaryPi (FullData.A.row (138543 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342299) := ⟨Elkies28.K28Q029.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138543 : Fin 149155) 342299
    Elkies28.K28Q029.datum321.translatedRoot Elkies28.K28Q029.datum322.translatedRoot Elkies28.K28Q029.datum323.translatedRoot
    Elkies28.K28Q029.datum321.exponent Elkies28.K28Q029.datum322.exponent Elkies28.K28Q029.datum323.exponent
    Elkies28.K28Q029.datum321.root Elkies28.K28Q029.datum322.root Elkies28.K28Q029.datum323.root
    29338 29339 29340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum321 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum321 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum321 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum322 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum322 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum323 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum323 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138543) =
      [(29338, 2), (29339, 2), (29340, 2)])

/-- Fully split scalar CSR row 138544, above 342337. -/
theorem row_138544 : ordinaryPi (FullData.A.row (138544 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342337) := ⟨Elkies28.K28Q029.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138544 : Fin 149155) 342337
    Elkies28.K28Q029.datum325.translatedRoot Elkies28.K28Q029.datum326.translatedRoot Elkies28.K28Q029.datum327.translatedRoot
    Elkies28.K28Q029.datum325.exponent Elkies28.K28Q029.datum326.exponent Elkies28.K28Q029.datum327.exponent
    Elkies28.K28Q029.datum325.root Elkies28.K28Q029.datum326.root Elkies28.K28Q029.datum327.root
    29342 29343 29344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum325 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum325 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum326 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum326 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum326 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum327 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum327 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum327 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138544) =
      [(29342, 2), (29343, 2), (29344, 2)])

/-- Fully split scalar CSR row 138545, above 342341. -/
theorem row_138545 : ordinaryPi (FullData.A.row (138545 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 342341) := ⟨Elkies28.K28Q029.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138545 : Fin 149155) 342341
    Elkies28.K28Q029.datum328.translatedRoot Elkies28.K28Q029.datum329.translatedRoot Elkies28.K28Q029.datum330.translatedRoot
    Elkies28.K28Q029.datum328.exponent Elkies28.K28Q029.datum329.exponent Elkies28.K28Q029.datum330.exponent
    Elkies28.K28Q029.datum328.root Elkies28.K28Q029.datum329.root Elkies28.K28Q029.datum330.root
    29345 29346 29347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum328 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum328 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum329 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum329 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum330 ∈ Elkies28.K28C146.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum330 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138545) =
      [(29345, 2), (29346, 2), (29347, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
