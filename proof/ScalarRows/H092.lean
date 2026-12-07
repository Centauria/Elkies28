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
/-- Fully split scalar CSR row 142846, above 685199. -/
theorem row_142846 : ordinaryPi (FullData.A.row (142846 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 685199) := ⟨Elkies28.K28Z007.datum830.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142846 : Fin 149155) 685199
    Elkies28.K28Z007.datum830.translatedRoot Elkies28.K28Z007.datum831.translatedRoot Elkies28.K28Z007.datum832.translatedRoot
    Elkies28.K28Z007.datum830.exponent Elkies28.K28Z007.datum831.exponent Elkies28.K28Z007.datum832.exponent
    Elkies28.K28Z007.datum830.root Elkies28.K28Z007.datum831.root Elkies28.K28Z007.datum832.root
    55247 55248 55249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum830 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum830 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum830 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum831 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum831 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum831 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum832 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum832 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum832 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142846) =
      [(55247, 2), (55248, 2), (55249, 2)])

/-- Fully split scalar CSR row 142847, above 685369. -/
theorem row_142847 : ordinaryPi (FullData.A.row (142847 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 685369) := ⟨Elkies28.K28Z007.datum839.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142847 : Fin 149155) 685369
    Elkies28.K28Z007.datum839.translatedRoot Elkies28.K28Z007.datum840.translatedRoot Elkies28.K28Z007.datum841.translatedRoot
    Elkies28.K28Z007.datum839.exponent Elkies28.K28Z007.datum840.exponent Elkies28.K28Z007.datum841.exponent
    Elkies28.K28Z007.datum839.root Elkies28.K28Z007.datum840.root Elkies28.K28Z007.datum841.root
    55256 55257 55258
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum839 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum839 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum839 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum840 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum840 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum840 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum841 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum841 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum841 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55258, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142847) =
      [(55256, 2), (55257, 2), (55258, 2)])

/-- Fully split scalar CSR row 142848, above 685459. -/
theorem row_142848 : ordinaryPi (FullData.A.row (142848 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 685459) := ⟨Elkies28.K28Z007.datum845.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142848 : Fin 149155) 685459
    Elkies28.K28Z007.datum845.translatedRoot Elkies28.K28Z007.datum846.translatedRoot Elkies28.K28Z007.datum847.translatedRoot
    Elkies28.K28Z007.datum845.exponent Elkies28.K28Z007.datum846.exponent Elkies28.K28Z007.datum847.exponent
    Elkies28.K28Z007.datum845.root Elkies28.K28Z007.datum846.root Elkies28.K28Z007.datum847.root
    55262 55263 55264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum845 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum845 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum845 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum846 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum846 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum846 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum847 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum847 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum847 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142848) =
      [(55262, 2), (55263, 2), (55264, 2)])

/-- Fully split scalar CSR row 142849, above 685493. -/
theorem row_142849 : ordinaryPi (FullData.A.row (142849 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 685493) := ⟨Elkies28.K28Z007.datum849.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142849 : Fin 149155) 685493
    Elkies28.K28Z007.datum849.translatedRoot Elkies28.K28Z007.datum850.translatedRoot Elkies28.K28Z007.datum851.translatedRoot
    Elkies28.K28Z007.datum849.exponent Elkies28.K28Z007.datum850.exponent Elkies28.K28Z007.datum851.exponent
    Elkies28.K28Z007.datum849.root Elkies28.K28Z007.datum850.root Elkies28.K28Z007.datum851.root
    55266 55267 55268
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum849 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum849 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum849 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum850 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum850 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum850 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum851 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum851 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum851 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55268, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142849) =
      [(55266, 2), (55267, 2), (55268, 2)])

/-- Fully split scalar CSR row 142850, above 685819. -/
theorem row_142850 : ordinaryPi (FullData.A.row (142850 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 685819) := ⟨Elkies28.K28Z007.datum867.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142850 : Fin 149155) 685819
    Elkies28.K28Z007.datum867.translatedRoot Elkies28.K28Z007.datum868.translatedRoot Elkies28.K28Z007.datum869.translatedRoot
    Elkies28.K28Z007.datum867.exponent Elkies28.K28Z007.datum868.exponent Elkies28.K28Z007.datum869.exponent
    Elkies28.K28Z007.datum867.root Elkies28.K28Z007.datum868.root Elkies28.K28Z007.datum869.root
    55284 55285 55286
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum867 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum867 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum867 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum868 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum868 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum868 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum869 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum869 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum869 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55286, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142850) =
      [(55284, 2), (55285, 2), (55286, 2)])

/-- Fully split scalar CSR row 142851, above 685849. -/
theorem row_142851 : ordinaryPi (FullData.A.row (142851 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 685849) := ⟨Elkies28.K28Z007.datum870.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142851 : Fin 149155) 685849
    Elkies28.K28Z007.datum870.translatedRoot Elkies28.K28Z007.datum871.translatedRoot Elkies28.K28Z007.datum872.translatedRoot
    Elkies28.K28Z007.datum870.exponent Elkies28.K28Z007.datum871.exponent Elkies28.K28Z007.datum872.exponent
    Elkies28.K28Z007.datum870.root Elkies28.K28Z007.datum871.root Elkies28.K28Z007.datum872.root
    55287 55288 55289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum870 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum870 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum870 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum871 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum871 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum871 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum872 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum872 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum872 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142851) =
      [(55287, 2), (55288, 2), (55289, 2)])

/-- Fully split scalar CSR row 142852, above 685991. -/
theorem row_142852 : ordinaryPi (FullData.A.row (142852 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 685991) := ⟨Elkies28.K28Z007.datum875.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142852 : Fin 149155) 685991
    Elkies28.K28Z007.datum875.translatedRoot Elkies28.K28Z007.datum876.translatedRoot Elkies28.K28Z007.datum877.translatedRoot
    Elkies28.K28Z007.datum875.exponent Elkies28.K28Z007.datum876.exponent Elkies28.K28Z007.datum877.exponent
    Elkies28.K28Z007.datum875.root Elkies28.K28Z007.datum876.root Elkies28.K28Z007.datum877.root
    55292 55293 55294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum875 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum875 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum875 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum876 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum876 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum876 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum877 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum877 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum877 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142852) =
      [(55292, 2), (55293, 2), (55294, 2)])

/-- Fully split scalar CSR row 142853, above 686003. -/
theorem row_142853 : ordinaryPi (FullData.A.row (142853 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 686003) := ⟨Elkies28.K28Z007.datum878.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142853 : Fin 149155) 686003
    Elkies28.K28Z007.datum878.translatedRoot Elkies28.K28Z007.datum879.translatedRoot Elkies28.K28Z007.datum880.translatedRoot
    Elkies28.K28Z007.datum878.exponent Elkies28.K28Z007.datum879.exponent Elkies28.K28Z007.datum880.exponent
    Elkies28.K28Z007.datum878.root Elkies28.K28Z007.datum879.root Elkies28.K28Z007.datum880.root
    55295 55296 55297
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum878 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum878 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum878 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum879 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum879 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum879 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum880 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum880 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum880 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55297, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142853) =
      [(55295, 2), (55296, 2), (55297, 2)])

/-- Fully split scalar CSR row 142854, above 686099. -/
theorem row_142854 : ordinaryPi (FullData.A.row (142854 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 686099) := ⟨Elkies28.K28Z007.datum887.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142854 : Fin 149155) 686099
    Elkies28.K28Z007.datum887.translatedRoot Elkies28.K28Z007.datum888.translatedRoot Elkies28.K28Z007.datum889.translatedRoot
    Elkies28.K28Z007.datum887.exponent Elkies28.K28Z007.datum888.exponent Elkies28.K28Z007.datum889.exponent
    Elkies28.K28Z007.datum887.root Elkies28.K28Z007.datum888.root Elkies28.K28Z007.datum889.root
    55304 55305 55306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum887 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum887 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum887 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum888 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum888 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum888 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum889 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum889 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum889 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142854) =
      [(55304, 2), (55305, 2), (55306, 2)])

/-- Fully split scalar CSR row 142855, above 686173. -/
theorem row_142855 : ordinaryPi (FullData.A.row (142855 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 686173) := ⟨Elkies28.K28Z007.datum894.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142855 : Fin 149155) 686173
    Elkies28.K28Z007.datum894.translatedRoot Elkies28.K28Z007.datum895.translatedRoot Elkies28.K28Z007.datum896.translatedRoot
    Elkies28.K28Z007.datum894.exponent Elkies28.K28Z007.datum895.exponent Elkies28.K28Z007.datum896.exponent
    Elkies28.K28Z007.datum894.root Elkies28.K28Z007.datum895.root Elkies28.K28Z007.datum896.root
    55311 55312 55313
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum894 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum894 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum894 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum895 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum895 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum895 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum896 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum896 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum896 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55313, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142855) =
      [(55311, 2), (55312, 2), (55313, 2)])

/-- Fully split scalar CSR row 142856, above 686177. -/
theorem row_142856 : ordinaryPi (FullData.A.row (142856 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 686177) := ⟨Elkies28.K28Z007.datum897.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142856 : Fin 149155) 686177
    Elkies28.K28Z007.datum897.translatedRoot Elkies28.K28Z007.datum898.translatedRoot Elkies28.K28Z007.datum899.translatedRoot
    Elkies28.K28Z007.datum897.exponent Elkies28.K28Z007.datum898.exponent Elkies28.K28Z007.datum899.exponent
    Elkies28.K28Z007.datum897.root Elkies28.K28Z007.datum898.root Elkies28.K28Z007.datum899.root
    55314 55315 55316
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum897 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum897 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum897 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum898 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum898 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum898 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum899 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum899 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum899 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55316, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142856) =
      [(55314, 2), (55315, 2), (55316, 2)])

/-- Fully split scalar CSR row 142857, above 686267. -/
theorem row_142857 : ordinaryPi (FullData.A.row (142857 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 686267) := ⟨Elkies28.K28Z007.datum900.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142857 : Fin 149155) 686267
    Elkies28.K28Z007.datum900.translatedRoot Elkies28.K28Z007.datum901.translatedRoot Elkies28.K28Z007.datum902.translatedRoot
    Elkies28.K28Z007.datum900.exponent Elkies28.K28Z007.datum901.exponent Elkies28.K28Z007.datum902.exponent
    Elkies28.K28Z007.datum900.root Elkies28.K28Z007.datum901.root Elkies28.K28Z007.datum902.root
    55317 55318 55319
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum900 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum900 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum900 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum901 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum901 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum901 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum902 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum902 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum902 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55319, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142857) =
      [(55317, 2), (55318, 2), (55319, 2)])

/-- Fully split scalar CSR row 142858, above 686339. -/
theorem row_142858 : ordinaryPi (FullData.A.row (142858 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 686339) := ⟨Elkies28.K28Z007.datum907.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142858 : Fin 149155) 686339
    Elkies28.K28Z007.datum907.translatedRoot Elkies28.K28Z007.datum908.translatedRoot Elkies28.K28Z007.datum909.translatedRoot
    Elkies28.K28Z007.datum907.exponent Elkies28.K28Z007.datum908.exponent Elkies28.K28Z007.datum909.exponent
    Elkies28.K28Z007.datum907.root Elkies28.K28Z007.datum908.root Elkies28.K28Z007.datum909.root
    55324 55325 55326
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum907 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum907 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum907 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum908 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum908 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum908 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum909 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum909 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum909 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55326, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142858) =
      [(55324, 2), (55325, 2), (55326, 2)])

/-- Fully split scalar CSR row 142859, above 686417. -/
theorem row_142859 : ordinaryPi (FullData.A.row (142859 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 686417) := ⟨Elkies28.K28Z007.datum911.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142859 : Fin 149155) 686417
    Elkies28.K28Z007.datum911.translatedRoot Elkies28.K28Z007.datum912.translatedRoot Elkies28.K28Z007.datum913.translatedRoot
    Elkies28.K28Z007.datum911.exponent Elkies28.K28Z007.datum912.exponent Elkies28.K28Z007.datum913.exponent
    Elkies28.K28Z007.datum911.root Elkies28.K28Z007.datum912.root Elkies28.K28Z007.datum913.root
    55328 55329 55330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum911 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum911 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum911 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum912 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum912 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum912 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum913 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum913 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum913 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142859) =
      [(55328, 2), (55329, 2), (55330, 2)])

/-- Fully split scalar CSR row 142860, above 686453. -/
theorem row_142860 : ordinaryPi (FullData.A.row (142860 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 686453) := ⟨Elkies28.K28Z007.datum916.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142860 : Fin 149155) 686453
    Elkies28.K28Z007.datum916.translatedRoot Elkies28.K28Z007.datum917.translatedRoot Elkies28.K28Z007.datum918.translatedRoot
    Elkies28.K28Z007.datum916.exponent Elkies28.K28Z007.datum917.exponent Elkies28.K28Z007.datum918.exponent
    Elkies28.K28Z007.datum916.root Elkies28.K28Z007.datum917.root Elkies28.K28Z007.datum918.root
    55333 55334 55335
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum916 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum916 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum916 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum917 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum917 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum917 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum918 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum918 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum918 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55335, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142860) =
      [(55333, 2), (55334, 2), (55335, 2)])

/-- Fully split scalar CSR row 142861, above 686671. -/
theorem row_142861 : ordinaryPi (FullData.A.row (142861 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 686671) := ⟨Elkies28.K28Z007.datum925.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142861 : Fin 149155) 686671
    Elkies28.K28Z007.datum925.translatedRoot Elkies28.K28Z007.datum926.translatedRoot Elkies28.K28Z007.datum927.translatedRoot
    Elkies28.K28Z007.datum925.exponent Elkies28.K28Z007.datum926.exponent Elkies28.K28Z007.datum927.exponent
    Elkies28.K28Z007.datum925.root Elkies28.K28Z007.datum926.root Elkies28.K28Z007.datum927.root
    55342 55343 55344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum925 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum925 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum925 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum926 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum926 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum926 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum927 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum927 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum927 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142861) =
      [(55342, 2), (55343, 2), (55344, 2)])

/-- Fully split scalar CSR row 142862, above 686729. -/
theorem row_142862 : ordinaryPi (FullData.A.row (142862 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 686729) := ⟨Elkies28.K28Z007.datum928.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142862 : Fin 149155) 686729
    Elkies28.K28Z007.datum928.translatedRoot Elkies28.K28Z007.datum929.translatedRoot Elkies28.K28Z007.datum930.translatedRoot
    Elkies28.K28Z007.datum928.exponent Elkies28.K28Z007.datum929.exponent Elkies28.K28Z007.datum930.exponent
    Elkies28.K28Z007.datum928.root Elkies28.K28Z007.datum929.root Elkies28.K28Z007.datum930.root
    55345 55346 55347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum928 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum928 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum928 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum929 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum929 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum929 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum930 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum930 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum930 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142862) =
      [(55345, 2), (55346, 2), (55347, 2)])

/-- Fully split scalar CSR row 142863, above 686789. -/
theorem row_142863 : ordinaryPi (FullData.A.row (142863 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 686789) := ⟨Elkies28.K28Z007.datum934.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142863 : Fin 149155) 686789
    Elkies28.K28Z007.datum934.translatedRoot Elkies28.K28Z007.datum935.translatedRoot Elkies28.K28Z007.datum936.translatedRoot
    Elkies28.K28Z007.datum934.exponent Elkies28.K28Z007.datum935.exponent Elkies28.K28Z007.datum936.exponent
    Elkies28.K28Z007.datum934.root Elkies28.K28Z007.datum935.root Elkies28.K28Z007.datum936.root
    55351 55352 55353
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum934 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum934 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum934 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum935 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum935 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum935 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum936 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum936 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum936 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55353, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142863) =
      [(55351, 2), (55352, 2), (55353, 2)])

/-- Fully split scalar CSR row 142864, above 686977. -/
theorem row_142864 : ordinaryPi (FullData.A.row (142864 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 686977) := ⟨Elkies28.K28Z007.datum948.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142864 : Fin 149155) 686977
    Elkies28.K28Z007.datum948.translatedRoot Elkies28.K28Z007.datum949.translatedRoot Elkies28.K28Z007.datum950.translatedRoot
    Elkies28.K28Z007.datum948.exponent Elkies28.K28Z007.datum949.exponent Elkies28.K28Z007.datum950.exponent
    Elkies28.K28Z007.datum948.root Elkies28.K28Z007.datum949.root Elkies28.K28Z007.datum950.root
    55365 55366 55367
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum948 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum948 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum948 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum949 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum949 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum949 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum950 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum950 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum950 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55367, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142864) =
      [(55365, 2), (55366, 2), (55367, 2)])

/-- Fully split scalar CSR row 142865, above 687013. -/
theorem row_142865 : ordinaryPi (FullData.A.row (142865 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687013) := ⟨Elkies28.K28Z007.datum952.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142865 : Fin 149155) 687013
    Elkies28.K28Z007.datum952.translatedRoot Elkies28.K28Z007.datum953.translatedRoot Elkies28.K28Z007.datum954.translatedRoot
    Elkies28.K28Z007.datum952.exponent Elkies28.K28Z007.datum953.exponent Elkies28.K28Z007.datum954.exponent
    Elkies28.K28Z007.datum952.root Elkies28.K28Z007.datum953.root Elkies28.K28Z007.datum954.root
    55369 55370 55371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum952 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum952 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum952 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum953 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum953 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum953 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum954 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum954 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum954 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142865) =
      [(55369, 2), (55370, 2), (55371, 2)])

/-- Fully split scalar CSR row 142866, above 687017. -/
theorem row_142866 : ordinaryPi (FullData.A.row (142866 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687017) := ⟨Elkies28.K28Z007.datum955.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142866 : Fin 149155) 687017
    Elkies28.K28Z007.datum955.translatedRoot Elkies28.K28Z007.datum956.translatedRoot Elkies28.K28Z007.datum957.translatedRoot
    Elkies28.K28Z007.datum955.exponent Elkies28.K28Z007.datum956.exponent Elkies28.K28Z007.datum957.exponent
    Elkies28.K28Z007.datum955.root Elkies28.K28Z007.datum956.root Elkies28.K28Z007.datum957.root
    55372 55373 55374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum955 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum955 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum955 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum956 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum956 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum956 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum957 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum957 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum957 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142866) =
      [(55372, 2), (55373, 2), (55374, 2)])

/-- Fully split scalar CSR row 142867, above 687031. -/
theorem row_142867 : ordinaryPi (FullData.A.row (142867 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687031) := ⟨Elkies28.K28Z007.datum959.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142867 : Fin 149155) 687031
    Elkies28.K28Z007.datum959.translatedRoot Elkies28.K28Z007.datum960.translatedRoot Elkies28.K28Z007.datum961.translatedRoot
    Elkies28.K28Z007.datum959.exponent Elkies28.K28Z007.datum960.exponent Elkies28.K28Z007.datum961.exponent
    Elkies28.K28Z007.datum959.root Elkies28.K28Z007.datum960.root Elkies28.K28Z007.datum961.root
    55376 55377 55378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum959 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum959 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum959 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum960 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum960 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum960 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum961 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum961 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum961 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142867) =
      [(55376, 2), (55377, 2), (55378, 2)])

/-- Fully split scalar CSR row 142868, above 687041. -/
theorem row_142868 : ordinaryPi (FullData.A.row (142868 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687041) := ⟨Elkies28.K28Z007.datum962.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142868 : Fin 149155) 687041
    Elkies28.K28Z007.datum962.translatedRoot Elkies28.K28Z007.datum963.translatedRoot Elkies28.K28Z007.datum964.translatedRoot
    Elkies28.K28Z007.datum962.exponent Elkies28.K28Z007.datum963.exponent Elkies28.K28Z007.datum964.exponent
    Elkies28.K28Z007.datum962.root Elkies28.K28Z007.datum963.root Elkies28.K28Z007.datum964.root
    55379 55380 55381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum962 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum962 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum962 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum963 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum963 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum963 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum964 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum964 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum964 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142868) =
      [(55379, 2), (55380, 2), (55381, 2)])

/-- Fully split scalar CSR row 142869, above 687107. -/
theorem row_142869 : ordinaryPi (FullData.A.row (142869 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687107) := ⟨Elkies28.K28Z007.datum967.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142869 : Fin 149155) 687107
    Elkies28.K28Z007.datum967.translatedRoot Elkies28.K28Z007.datum968.translatedRoot Elkies28.K28Z007.datum969.translatedRoot
    Elkies28.K28Z007.datum967.exponent Elkies28.K28Z007.datum968.exponent Elkies28.K28Z007.datum969.exponent
    Elkies28.K28Z007.datum967.root Elkies28.K28Z007.datum968.root Elkies28.K28Z007.datum969.root
    55384 55385 55386
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum967 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum967 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum967 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum968 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum968 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum968 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum969 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum969 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum969 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55386, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142869) =
      [(55384, 2), (55385, 2), (55386, 2)])

/-- Fully split scalar CSR row 142870, above 687151. -/
theorem row_142870 : ordinaryPi (FullData.A.row (142870 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687151) := ⟨Elkies28.K28Z007.datum971.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142870 : Fin 149155) 687151
    Elkies28.K28Z007.datum971.translatedRoot Elkies28.K28Z007.datum972.translatedRoot Elkies28.K28Z007.datum973.translatedRoot
    Elkies28.K28Z007.datum971.exponent Elkies28.K28Z007.datum972.exponent Elkies28.K28Z007.datum973.exponent
    Elkies28.K28Z007.datum971.root Elkies28.K28Z007.datum972.root Elkies28.K28Z007.datum973.root
    55388 55389 55390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum971 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum971 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum971 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum972 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum972 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum972 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum973 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum973 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum973 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142870) =
      [(55388, 2), (55389, 2), (55390, 2)])

/-- Fully split scalar CSR row 142871, above 687299. -/
theorem row_142871 : ordinaryPi (FullData.A.row (142871 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687299) := ⟨Elkies28.K28Z007.datum978.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142871 : Fin 149155) 687299
    Elkies28.K28Z007.datum978.translatedRoot Elkies28.K28Z007.datum979.translatedRoot Elkies28.K28Z007.datum980.translatedRoot
    Elkies28.K28Z007.datum978.exponent Elkies28.K28Z007.datum979.exponent Elkies28.K28Z007.datum980.exponent
    Elkies28.K28Z007.datum978.root Elkies28.K28Z007.datum979.root Elkies28.K28Z007.datum980.root
    55395 55396 55397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum978 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum978 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum978 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum979 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum979 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum979 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum980 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum980 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum980 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142871) =
      [(55395, 2), (55396, 2), (55397, 2)])

/-- Fully split scalar CSR row 142872, above 687383. -/
theorem row_142872 : ordinaryPi (FullData.A.row (142872 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687383) := ⟨Elkies28.K28Z007.datum986.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142872 : Fin 149155) 687383
    Elkies28.K28Z007.datum986.translatedRoot Elkies28.K28Z007.datum987.translatedRoot Elkies28.K28Z007.datum988.translatedRoot
    Elkies28.K28Z007.datum986.exponent Elkies28.K28Z007.datum987.exponent Elkies28.K28Z007.datum988.exponent
    Elkies28.K28Z007.datum986.root Elkies28.K28Z007.datum987.root Elkies28.K28Z007.datum988.root
    55403 55404 55405
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum986 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum986 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum986 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum987 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum987 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum987 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum988 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum988 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum988 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55405, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142872) =
      [(55403, 2), (55404, 2), (55405, 2)])

/-- Fully split scalar CSR row 142873, above 687443. -/
theorem row_142873 : ordinaryPi (FullData.A.row (142873 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687443) := ⟨Elkies28.K28Z007.datum993.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142873 : Fin 149155) 687443
    Elkies28.K28Z007.datum993.translatedRoot Elkies28.K28Z007.datum994.translatedRoot Elkies28.K28Z007.datum995.translatedRoot
    Elkies28.K28Z007.datum993.exponent Elkies28.K28Z007.datum994.exponent Elkies28.K28Z007.datum995.exponent
    Elkies28.K28Z007.datum993.root Elkies28.K28Z007.datum994.root Elkies28.K28Z007.datum995.root
    55410 55411 55412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum993 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum993 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum993 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum994 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum994 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum994 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum995 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum995 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum995 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142873) =
      [(55410, 2), (55411, 2), (55412, 2)])

/-- Fully split scalar CSR row 142874, above 687461. -/
theorem row_142874 : ordinaryPi (FullData.A.row (142874 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687461) := ⟨Elkies28.K28Z007.datum996.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142874 : Fin 149155) 687461
    Elkies28.K28Z007.datum996.translatedRoot Elkies28.K28Z007.datum997.translatedRoot Elkies28.K28Z007.datum998.translatedRoot
    Elkies28.K28Z007.datum996.exponent Elkies28.K28Z007.datum997.exponent Elkies28.K28Z007.datum998.exponent
    Elkies28.K28Z007.datum996.root Elkies28.K28Z007.datum997.root Elkies28.K28Z007.datum998.root
    55413 55414 55415
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum996 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum996 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum996 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum997 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum997 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum997 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum998 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum998 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum998 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55415, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142874) =
      [(55413, 2), (55414, 2), (55415, 2)])

/-- Fully split scalar CSR row 142875, above 687499. -/
theorem row_142875 : ordinaryPi (FullData.A.row (142875 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687499) := ⟨Elkies28.K28Z008.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142875 : Fin 149155) 687499
    Elkies28.K28Z008.datum000.translatedRoot Elkies28.K28Z008.datum001.translatedRoot Elkies28.K28Z008.datum002.translatedRoot
    Elkies28.K28Z008.datum000.exponent Elkies28.K28Z008.datum001.exponent Elkies28.K28Z008.datum002.exponent
    Elkies28.K28Z008.datum000.root Elkies28.K28Z008.datum001.root Elkies28.K28Z008.datum002.root
    55417 55418 55419
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum000 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum000 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum000 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum001 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum001 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum001 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum002 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum002 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum002 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55419, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142875) =
      [(55417, 2), (55418, 2), (55419, 2)])

/-- Fully split scalar CSR row 142876, above 687637. -/
theorem row_142876 : ordinaryPi (FullData.A.row (142876 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687637) := ⟨Elkies28.K28Z008.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142876 : Fin 149155) 687637
    Elkies28.K28Z008.datum009.translatedRoot Elkies28.K28Z008.datum010.translatedRoot Elkies28.K28Z008.datum011.translatedRoot
    Elkies28.K28Z008.datum009.exponent Elkies28.K28Z008.datum010.exponent Elkies28.K28Z008.datum011.exponent
    Elkies28.K28Z008.datum009.root Elkies28.K28Z008.datum010.root Elkies28.K28Z008.datum011.root
    55426 55427 55428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum009 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum009 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum009 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum010 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum010 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum010 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum011 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum011 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum011 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142876) =
      [(55426, 2), (55427, 2), (55428, 2)])

/-- Fully split scalar CSR row 142877, above 687679. -/
theorem row_142877 : ordinaryPi (FullData.A.row (142877 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687679) := ⟨Elkies28.K28Z008.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142877 : Fin 149155) 687679
    Elkies28.K28Z008.datum014.translatedRoot Elkies28.K28Z008.datum015.translatedRoot Elkies28.K28Z008.datum016.translatedRoot
    Elkies28.K28Z008.datum014.exponent Elkies28.K28Z008.datum015.exponent Elkies28.K28Z008.datum016.exponent
    Elkies28.K28Z008.datum014.root Elkies28.K28Z008.datum015.root Elkies28.K28Z008.datum016.root
    55431 55432 55433
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum014 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum014 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum014 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum015 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum015 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum015 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum016 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum016 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum016 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55433, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142877) =
      [(55431, 2), (55432, 2), (55433, 2)])

/-- Fully split scalar CSR row 142878, above 687779. -/
theorem row_142878 : ordinaryPi (FullData.A.row (142878 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687779) := ⟨Elkies28.K28Z008.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142878 : Fin 149155) 687779
    Elkies28.K28Z008.datum024.translatedRoot Elkies28.K28Z008.datum025.translatedRoot Elkies28.K28Z008.datum026.translatedRoot
    Elkies28.K28Z008.datum024.exponent Elkies28.K28Z008.datum025.exponent Elkies28.K28Z008.datum026.exponent
    Elkies28.K28Z008.datum024.root Elkies28.K28Z008.datum025.root Elkies28.K28Z008.datum026.root
    55441 55442 55443
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum024 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum024 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum024 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum025 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum025 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum025 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum026 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum026 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum026 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55443, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142878) =
      [(55441, 2), (55442, 2), (55443, 2)])

/-- Fully split scalar CSR row 142879, above 687823. -/
theorem row_142879 : ordinaryPi (FullData.A.row (142879 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687823) := ⟨Elkies28.K28Z008.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142879 : Fin 149155) 687823
    Elkies28.K28Z008.datum028.translatedRoot Elkies28.K28Z008.datum029.translatedRoot Elkies28.K28Z008.datum030.translatedRoot
    Elkies28.K28Z008.datum028.exponent Elkies28.K28Z008.datum029.exponent Elkies28.K28Z008.datum030.exponent
    Elkies28.K28Z008.datum028.root Elkies28.K28Z008.datum029.root Elkies28.K28Z008.datum030.root
    55445 55446 55447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum028 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum028 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum028 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum029 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum029 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum029 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum030 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum030 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum030 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142879) =
      [(55445, 2), (55446, 2), (55447, 2)])

/-- Fully split scalar CSR row 142880, above 687847. -/
theorem row_142880 : ordinaryPi (FullData.A.row (142880 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687847) := ⟨Elkies28.K28Z008.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142880 : Fin 149155) 687847
    Elkies28.K28Z008.datum032.translatedRoot Elkies28.K28Z008.datum033.translatedRoot Elkies28.K28Z008.datum034.translatedRoot
    Elkies28.K28Z008.datum032.exponent Elkies28.K28Z008.datum033.exponent Elkies28.K28Z008.datum034.exponent
    Elkies28.K28Z008.datum032.root Elkies28.K28Z008.datum033.root Elkies28.K28Z008.datum034.root
    55449 55450 55451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum032 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum032 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum032 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum033 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum033 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum033 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum034 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum034 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum034 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142880) =
      [(55449, 2), (55450, 2), (55451, 2)])

/-- Fully split scalar CSR row 142881, above 687893. -/
theorem row_142881 : ordinaryPi (FullData.A.row (142881 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687893) := ⟨Elkies28.K28Z008.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142881 : Fin 149155) 687893
    Elkies28.K28Z008.datum035.translatedRoot Elkies28.K28Z008.datum036.translatedRoot Elkies28.K28Z008.datum037.translatedRoot
    Elkies28.K28Z008.datum035.exponent Elkies28.K28Z008.datum036.exponent Elkies28.K28Z008.datum037.exponent
    Elkies28.K28Z008.datum035.root Elkies28.K28Z008.datum036.root Elkies28.K28Z008.datum037.root
    55452 55453 55454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum035 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum035 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum035 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum036 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum036 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum036 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum037 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum037 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum037 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142881) =
      [(55452, 2), (55453, 2), (55454, 2)])

/-- Fully split scalar CSR row 142882, above 687931. -/
theorem row_142882 : ordinaryPi (FullData.A.row (142882 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 687931) := ⟨Elkies28.K28Z008.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142882 : Fin 149155) 687931
    Elkies28.K28Z008.datum041.translatedRoot Elkies28.K28Z008.datum042.translatedRoot Elkies28.K28Z008.datum043.translatedRoot
    Elkies28.K28Z008.datum041.exponent Elkies28.K28Z008.datum042.exponent Elkies28.K28Z008.datum043.exponent
    Elkies28.K28Z008.datum041.root Elkies28.K28Z008.datum042.root Elkies28.K28Z008.datum043.root
    55458 55459 55460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum041 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum041 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum041 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum042 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum042 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum042 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum043 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum043 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum043 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142882) =
      [(55458, 2), (55459, 2), (55460, 2)])

/-- Fully split scalar CSR row 142883, above 688027. -/
theorem row_142883 : ordinaryPi (FullData.A.row (142883 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 688027) := ⟨Elkies28.K28Z008.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142883 : Fin 149155) 688027
    Elkies28.K28Z008.datum048.translatedRoot Elkies28.K28Z008.datum049.translatedRoot Elkies28.K28Z008.datum050.translatedRoot
    Elkies28.K28Z008.datum048.exponent Elkies28.K28Z008.datum049.exponent Elkies28.K28Z008.datum050.exponent
    Elkies28.K28Z008.datum048.root Elkies28.K28Z008.datum049.root Elkies28.K28Z008.datum050.root
    55465 55466 55467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum048 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum048 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum048 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum049 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum049 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum049 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum050 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum050 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum050 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142883) =
      [(55465, 2), (55466, 2), (55467, 2)])

/-- Fully split scalar CSR row 142884, above 688097. -/
theorem row_142884 : ordinaryPi (FullData.A.row (142884 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 688097) := ⟨Elkies28.K28Z008.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142884 : Fin 149155) 688097
    Elkies28.K28Z008.datum054.translatedRoot Elkies28.K28Z008.datum055.translatedRoot Elkies28.K28Z008.datum056.translatedRoot
    Elkies28.K28Z008.datum054.exponent Elkies28.K28Z008.datum055.exponent Elkies28.K28Z008.datum056.exponent
    Elkies28.K28Z008.datum054.root Elkies28.K28Z008.datum055.root Elkies28.K28Z008.datum056.root
    55471 55472 55473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum054 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum054 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum054 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum055 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum055 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum055 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum056 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum056 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum056 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142884) =
      [(55471, 2), (55472, 2), (55473, 2)])

/-- Fully split scalar CSR row 142885, above 688201. -/
theorem row_142885 : ordinaryPi (FullData.A.row (142885 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 688201) := ⟨Elkies28.K28Z008.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142885 : Fin 149155) 688201
    Elkies28.K28Z008.datum061.translatedRoot Elkies28.K28Z008.datum062.translatedRoot Elkies28.K28Z008.datum063.translatedRoot
    Elkies28.K28Z008.datum061.exponent Elkies28.K28Z008.datum062.exponent Elkies28.K28Z008.datum063.exponent
    Elkies28.K28Z008.datum061.root Elkies28.K28Z008.datum062.root Elkies28.K28Z008.datum063.root
    55478 55479 55480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum061 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum061 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum061 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum062 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum062 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum062 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum063 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum063 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum063 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142885) =
      [(55478, 2), (55479, 2), (55480, 2)])

/-- Fully split scalar CSR row 142886, above 688249. -/
theorem row_142886 : ordinaryPi (FullData.A.row (142886 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 688249) := ⟨Elkies28.K28Z008.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142886 : Fin 149155) 688249
    Elkies28.K28Z008.datum065.translatedRoot Elkies28.K28Z008.datum066.translatedRoot Elkies28.K28Z008.datum067.translatedRoot
    Elkies28.K28Z008.datum065.exponent Elkies28.K28Z008.datum066.exponent Elkies28.K28Z008.datum067.exponent
    Elkies28.K28Z008.datum065.root Elkies28.K28Z008.datum066.root Elkies28.K28Z008.datum067.root
    55482 55483 55484
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum065 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum065 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum065 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum066 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum066 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum066 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum067 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum067 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum067 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55484, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142886) =
      [(55482, 2), (55483, 2), (55484, 2)])

/-- Fully split scalar CSR row 142887, above 688433. -/
theorem row_142887 : ordinaryPi (FullData.A.row (142887 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 688433) := ⟨Elkies28.K28Z008.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142887 : Fin 149155) 688433
    Elkies28.K28Z008.datum072.translatedRoot Elkies28.K28Z008.datum073.translatedRoot Elkies28.K28Z008.datum074.translatedRoot
    Elkies28.K28Z008.datum072.exponent Elkies28.K28Z008.datum073.exponent Elkies28.K28Z008.datum074.exponent
    Elkies28.K28Z008.datum072.root Elkies28.K28Z008.datum073.root Elkies28.K28Z008.datum074.root
    55489 55490 55491
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum072 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum072 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum072 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum073 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum073 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum073 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum074 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum074 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum074 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55491, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142887) =
      [(55489, 2), (55490, 2), (55491, 2)])

/-- Fully split scalar CSR row 142888, above 688669. -/
theorem row_142888 : ordinaryPi (FullData.A.row (142888 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 688669) := ⟨Elkies28.K28Z008.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142888 : Fin 149155) 688669
    Elkies28.K28Z008.datum088.translatedRoot Elkies28.K28Z008.datum089.translatedRoot Elkies28.K28Z008.datum090.translatedRoot
    Elkies28.K28Z008.datum088.exponent Elkies28.K28Z008.datum089.exponent Elkies28.K28Z008.datum090.exponent
    Elkies28.K28Z008.datum088.root Elkies28.K28Z008.datum089.root Elkies28.K28Z008.datum090.root
    55505 55506 55507
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum088 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum088 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum088 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum089 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum089 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum089 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum090 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum090 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum090 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55507, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142888) =
      [(55505, 2), (55506, 2), (55507, 2)])

/-- Fully split scalar CSR row 142889, above 688697. -/
theorem row_142889 : ordinaryPi (FullData.A.row (142889 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 688697) := ⟨Elkies28.K28Z008.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142889 : Fin 149155) 688697
    Elkies28.K28Z008.datum092.translatedRoot Elkies28.K28Z008.datum093.translatedRoot Elkies28.K28Z008.datum094.translatedRoot
    Elkies28.K28Z008.datum092.exponent Elkies28.K28Z008.datum093.exponent Elkies28.K28Z008.datum094.exponent
    Elkies28.K28Z008.datum092.root Elkies28.K28Z008.datum093.root Elkies28.K28Z008.datum094.root
    55509 55510 55511
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum092 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum092 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum092 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum093 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum093 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum093 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum094 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum094 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum094 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55511, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142889) =
      [(55509, 2), (55510, 2), (55511, 2)])

/-- Fully split scalar CSR row 142890, above 688741. -/
theorem row_142890 : ordinaryPi (FullData.A.row (142890 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 688741) := ⟨Elkies28.K28Z008.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142890 : Fin 149155) 688741
    Elkies28.K28Z008.datum098.translatedRoot Elkies28.K28Z008.datum099.translatedRoot Elkies28.K28Z008.datum100.translatedRoot
    Elkies28.K28Z008.datum098.exponent Elkies28.K28Z008.datum099.exponent Elkies28.K28Z008.datum100.exponent
    Elkies28.K28Z008.datum098.root Elkies28.K28Z008.datum099.root Elkies28.K28Z008.datum100.root
    55515 55516 55517
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum098 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum098 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum098 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum099 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum099 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum099 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum100 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum100 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum100 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55517, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142890) =
      [(55515, 2), (55516, 2), (55517, 2)])

/-- Fully split scalar CSR row 142891, above 688763. -/
theorem row_142891 : ordinaryPi (FullData.A.row (142891 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 688763) := ⟨Elkies28.K28Z008.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142891 : Fin 149155) 688763
    Elkies28.K28Z008.datum103.translatedRoot Elkies28.K28Z008.datum104.translatedRoot Elkies28.K28Z008.datum105.translatedRoot
    Elkies28.K28Z008.datum103.exponent Elkies28.K28Z008.datum104.exponent Elkies28.K28Z008.datum105.exponent
    Elkies28.K28Z008.datum103.root Elkies28.K28Z008.datum104.root Elkies28.K28Z008.datum105.root
    55520 55521 55522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum103 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum103 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum103 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum104 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum104 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum104 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum105 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum105 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum105 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142891) =
      [(55520, 2), (55521, 2), (55522, 2)])

/-- Fully split scalar CSR row 142892, above 688783. -/
theorem row_142892 : ordinaryPi (FullData.A.row (142892 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 688783) := ⟨Elkies28.K28Z008.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142892 : Fin 149155) 688783
    Elkies28.K28Z008.datum106.translatedRoot Elkies28.K28Z008.datum107.translatedRoot Elkies28.K28Z008.datum108.translatedRoot
    Elkies28.K28Z008.datum106.exponent Elkies28.K28Z008.datum107.exponent Elkies28.K28Z008.datum108.exponent
    Elkies28.K28Z008.datum106.root Elkies28.K28Z008.datum107.root Elkies28.K28Z008.datum108.root
    55523 55524 55525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum106 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum106 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum106 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum107 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum107 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum107 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum108 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum108 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum108 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142892) =
      [(55523, 2), (55524, 2), (55525, 2)])

/-- Fully split scalar CSR row 142893, above 688889. -/
theorem row_142893 : ordinaryPi (FullData.A.row (142893 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 688889) := ⟨Elkies28.K28Z008.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142893 : Fin 149155) 688889
    Elkies28.K28Z008.datum111.translatedRoot Elkies28.K28Z008.datum112.translatedRoot Elkies28.K28Z008.datum113.translatedRoot
    Elkies28.K28Z008.datum111.exponent Elkies28.K28Z008.datum112.exponent Elkies28.K28Z008.datum113.exponent
    Elkies28.K28Z008.datum111.root Elkies28.K28Z008.datum112.root Elkies28.K28Z008.datum113.root
    55528 55529 55530
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum111 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum111 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum111 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum112 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum112 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum112 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum113 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum113 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum113 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55530, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142893) =
      [(55528, 2), (55529, 2), (55530, 2)])

/-- Fully split scalar CSR row 142894, above 688999. -/
theorem row_142894 : ordinaryPi (FullData.A.row (142894 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 688999) := ⟨Elkies28.K28Z008.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142894 : Fin 149155) 688999
    Elkies28.K28Z008.datum118.translatedRoot Elkies28.K28Z008.datum119.translatedRoot Elkies28.K28Z008.datum120.translatedRoot
    Elkies28.K28Z008.datum118.exponent Elkies28.K28Z008.datum119.exponent Elkies28.K28Z008.datum120.exponent
    Elkies28.K28Z008.datum118.root Elkies28.K28Z008.datum119.root Elkies28.K28Z008.datum120.root
    55535 55536 55537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum118 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum118 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum118 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum119 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum119 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum119 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum120 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum120 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum120 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142894) =
      [(55535, 2), (55536, 2), (55537, 2)])

/-- Fully split scalar CSR row 142895, above 689077. -/
theorem row_142895 : ordinaryPi (FullData.A.row (142895 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 689077) := ⟨Elkies28.K28Z008.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142895 : Fin 149155) 689077
    Elkies28.K28Z008.datum125.translatedRoot Elkies28.K28Z008.datum126.translatedRoot Elkies28.K28Z008.datum127.translatedRoot
    Elkies28.K28Z008.datum125.exponent Elkies28.K28Z008.datum126.exponent Elkies28.K28Z008.datum127.exponent
    Elkies28.K28Z008.datum125.root Elkies28.K28Z008.datum126.root Elkies28.K28Z008.datum127.root
    55542 55543 55544
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum125 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum125 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum125 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum126 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum126 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum126 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum127 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum127 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum127 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55544, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142895) =
      [(55542, 2), (55543, 2), (55544, 2)])

/-- Fully split scalar CSR row 142896, above 689201. -/
theorem row_142896 : ordinaryPi (FullData.A.row (142896 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 689201) := ⟨Elkies28.K28Z008.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142896 : Fin 149155) 689201
    Elkies28.K28Z008.datum134.translatedRoot Elkies28.K28Z008.datum135.translatedRoot Elkies28.K28Z008.datum136.translatedRoot
    Elkies28.K28Z008.datum134.exponent Elkies28.K28Z008.datum135.exponent Elkies28.K28Z008.datum136.exponent
    Elkies28.K28Z008.datum134.root Elkies28.K28Z008.datum135.root Elkies28.K28Z008.datum136.root
    55551 55552 55553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum134 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum134 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum134 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum135 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum135 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum135 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum136 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum136 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum136 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142896) =
      [(55551, 2), (55552, 2), (55553, 2)])

/-- Fully split scalar CSR row 142897, above 689341. -/
theorem row_142897 : ordinaryPi (FullData.A.row (142897 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 689341) := ⟨Elkies28.K28Z008.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142897 : Fin 149155) 689341
    Elkies28.K28Z008.datum144.translatedRoot Elkies28.K28Z008.datum145.translatedRoot Elkies28.K28Z008.datum146.translatedRoot
    Elkies28.K28Z008.datum144.exponent Elkies28.K28Z008.datum145.exponent Elkies28.K28Z008.datum146.exponent
    Elkies28.K28Z008.datum144.root Elkies28.K28Z008.datum145.root Elkies28.K28Z008.datum146.root
    55561 55562 55563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum144 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum144 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum144 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum145 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum145 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum145 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum146 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum146 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum146 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142897) =
      [(55561, 2), (55562, 2), (55563, 2)])

/-- Fully split scalar CSR row 142898, above 689369. -/
theorem row_142898 : ordinaryPi (FullData.A.row (142898 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 689369) := ⟨Elkies28.K28Z008.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142898 : Fin 149155) 689369
    Elkies28.K28Z008.datum148.translatedRoot Elkies28.K28Z008.datum149.translatedRoot Elkies28.K28Z008.datum150.translatedRoot
    Elkies28.K28Z008.datum148.exponent Elkies28.K28Z008.datum149.exponent Elkies28.K28Z008.datum150.exponent
    Elkies28.K28Z008.datum148.root Elkies28.K28Z008.datum149.root Elkies28.K28Z008.datum150.root
    55565 55566 55567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum148 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum148 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum148 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum149 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum149 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum149 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum150 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum150 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum150 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142898) =
      [(55565, 2), (55566, 2), (55567, 2)])

/-- Fully split scalar CSR row 142899, above 689461. -/
theorem row_142899 : ordinaryPi (FullData.A.row (142899 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 689461) := ⟨Elkies28.K28Z008.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142899 : Fin 149155) 689461
    Elkies28.K28Z008.datum155.translatedRoot Elkies28.K28Z008.datum156.translatedRoot Elkies28.K28Z008.datum157.translatedRoot
    Elkies28.K28Z008.datum155.exponent Elkies28.K28Z008.datum156.exponent Elkies28.K28Z008.datum157.exponent
    Elkies28.K28Z008.datum155.root Elkies28.K28Z008.datum156.root Elkies28.K28Z008.datum157.root
    55572 55573 55574
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum155 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum155 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum155 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum156 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum156 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum156 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum157 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum157 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum157 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55574, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142899) =
      [(55572, 2), (55573, 2), (55574, 2)])

/-- Fully split scalar CSR row 142900, above 689693. -/
theorem row_142900 : ordinaryPi (FullData.A.row (142900 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 689693) := ⟨Elkies28.K28Z008.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142900 : Fin 149155) 689693
    Elkies28.K28Z008.datum168.translatedRoot Elkies28.K28Z008.datum169.translatedRoot Elkies28.K28Z008.datum170.translatedRoot
    Elkies28.K28Z008.datum168.exponent Elkies28.K28Z008.datum169.exponent Elkies28.K28Z008.datum170.exponent
    Elkies28.K28Z008.datum168.root Elkies28.K28Z008.datum169.root Elkies28.K28Z008.datum170.root
    55585 55586 55587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum168 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum168 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum168 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum169 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum169 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum169 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum170 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum170 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum170 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142900) =
      [(55585, 2), (55586, 2), (55587, 2)])

/-- Fully split scalar CSR row 142901, above 689699. -/
theorem row_142901 : ordinaryPi (FullData.A.row (142901 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 689699) := ⟨Elkies28.K28Z008.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142901 : Fin 149155) 689699
    Elkies28.K28Z008.datum171.translatedRoot Elkies28.K28Z008.datum172.translatedRoot Elkies28.K28Z008.datum173.translatedRoot
    Elkies28.K28Z008.datum171.exponent Elkies28.K28Z008.datum172.exponent Elkies28.K28Z008.datum173.exponent
    Elkies28.K28Z008.datum171.root Elkies28.K28Z008.datum172.root Elkies28.K28Z008.datum173.root
    55588 55589 55590
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum171 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum171 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum171 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum172 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum172 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum172 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum173 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum173 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum173 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55590, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142901) =
      [(55588, 2), (55589, 2), (55590, 2)])

/-- Fully split scalar CSR row 142902, above 689713. -/
theorem row_142902 : ordinaryPi (FullData.A.row (142902 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 689713) := ⟨Elkies28.K28Z008.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142902 : Fin 149155) 689713
    Elkies28.K28Z008.datum174.translatedRoot Elkies28.K28Z008.datum175.translatedRoot Elkies28.K28Z008.datum176.translatedRoot
    Elkies28.K28Z008.datum174.exponent Elkies28.K28Z008.datum175.exponent Elkies28.K28Z008.datum176.exponent
    Elkies28.K28Z008.datum174.root Elkies28.K28Z008.datum175.root Elkies28.K28Z008.datum176.root
    55591 55592 55593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum174 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum174 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum174 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum175 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum175 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum175 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum176 ∈ Elkies28.K28C277.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum176 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum176 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142902) =
      [(55591, 2), (55592, 2), (55593, 2)])

/-- Fully split scalar CSR row 142903, above 689869. -/
theorem row_142903 : ordinaryPi (FullData.A.row (142903 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 689869) := ⟨Elkies28.K28Z008.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142903 : Fin 149155) 689869
    Elkies28.K28Z008.datum186.translatedRoot Elkies28.K28Z008.datum187.translatedRoot Elkies28.K28Z008.datum188.translatedRoot
    Elkies28.K28Z008.datum186.exponent Elkies28.K28Z008.datum187.exponent Elkies28.K28Z008.datum188.exponent
    Elkies28.K28Z008.datum186.root Elkies28.K28Z008.datum187.root Elkies28.K28Z008.datum188.root
    55603 55604 55605
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum186 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum186 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum186 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum187 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum187 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum187 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum188 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum188 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum188 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55605, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142903) =
      [(55603, 2), (55604, 2), (55605, 2)])

/-- Fully split scalar CSR row 142904, above 689957. -/
theorem row_142904 : ordinaryPi (FullData.A.row (142904 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 689957) := ⟨Elkies28.K28Z008.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142904 : Fin 149155) 689957
    Elkies28.K28Z008.datum195.translatedRoot Elkies28.K28Z008.datum196.translatedRoot Elkies28.K28Z008.datum197.translatedRoot
    Elkies28.K28Z008.datum195.exponent Elkies28.K28Z008.datum196.exponent Elkies28.K28Z008.datum197.exponent
    Elkies28.K28Z008.datum195.root Elkies28.K28Z008.datum196.root Elkies28.K28Z008.datum197.root
    55612 55613 55614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum195 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum195 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum195 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum196 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum196 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum196 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum197 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum197 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum197 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142904) =
      [(55612, 2), (55613, 2), (55614, 2)])

/-- Fully split scalar CSR row 142905, above 689981. -/
theorem row_142905 : ordinaryPi (FullData.A.row (142905 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 689981) := ⟨Elkies28.K28Z008.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142905 : Fin 149155) 689981
    Elkies28.K28Z008.datum200.translatedRoot Elkies28.K28Z008.datum201.translatedRoot Elkies28.K28Z008.datum202.translatedRoot
    Elkies28.K28Z008.datum200.exponent Elkies28.K28Z008.datum201.exponent Elkies28.K28Z008.datum202.exponent
    Elkies28.K28Z008.datum200.root Elkies28.K28Z008.datum201.root Elkies28.K28Z008.datum202.root
    55617 55618 55619
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum200 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum200 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum200 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum201 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum201 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum201 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum202 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum202 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum202 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55619, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142905) =
      [(55617, 2), (55618, 2), (55619, 2)])

/-- Fully split scalar CSR row 142906, above 690037. -/
theorem row_142906 : ordinaryPi (FullData.A.row (142906 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 690037) := ⟨Elkies28.K28Z008.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142906 : Fin 149155) 690037
    Elkies28.K28Z008.datum204.translatedRoot Elkies28.K28Z008.datum205.translatedRoot Elkies28.K28Z008.datum206.translatedRoot
    Elkies28.K28Z008.datum204.exponent Elkies28.K28Z008.datum205.exponent Elkies28.K28Z008.datum206.exponent
    Elkies28.K28Z008.datum204.root Elkies28.K28Z008.datum205.root Elkies28.K28Z008.datum206.root
    55621 55622 55623
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum204 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum204 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum204 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum205 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum205 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum205 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum206 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum206 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum206 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55623, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142906) =
      [(55621, 2), (55622, 2), (55623, 2)])

/-- Fully split scalar CSR row 142907, above 690233. -/
theorem row_142907 : ordinaryPi (FullData.A.row (142907 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 690233) := ⟨Elkies28.K28Z008.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142907 : Fin 149155) 690233
    Elkies28.K28Z008.datum213.translatedRoot Elkies28.K28Z008.datum214.translatedRoot Elkies28.K28Z008.datum215.translatedRoot
    Elkies28.K28Z008.datum213.exponent Elkies28.K28Z008.datum214.exponent Elkies28.K28Z008.datum215.exponent
    Elkies28.K28Z008.datum213.root Elkies28.K28Z008.datum214.root Elkies28.K28Z008.datum215.root
    55630 55631 55632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum213 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum213 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum213 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum214 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum214 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum214 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum215 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum215 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum215 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142907) =
      [(55630, 2), (55631, 2), (55632, 2)])

/-- Fully split scalar CSR row 142908, above 690367. -/
theorem row_142908 : ordinaryPi (FullData.A.row (142908 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 690367) := ⟨Elkies28.K28Z008.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142908 : Fin 149155) 690367
    Elkies28.K28Z008.datum221.translatedRoot Elkies28.K28Z008.datum222.translatedRoot Elkies28.K28Z008.datum223.translatedRoot
    Elkies28.K28Z008.datum221.exponent Elkies28.K28Z008.datum222.exponent Elkies28.K28Z008.datum223.exponent
    Elkies28.K28Z008.datum221.root Elkies28.K28Z008.datum222.root Elkies28.K28Z008.datum223.root
    55638 55639 55640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum221 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum221 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum221 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum222 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum222 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum222 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum223 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum223 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum223 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142908) =
      [(55638, 2), (55639, 2), (55640, 2)])

/-- Fully split scalar CSR row 142909, above 690427. -/
theorem row_142909 : ordinaryPi (FullData.A.row (142909 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 690427) := ⟨Elkies28.K28Z008.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142909 : Fin 149155) 690427
    Elkies28.K28Z008.datum228.translatedRoot Elkies28.K28Z008.datum229.translatedRoot Elkies28.K28Z008.datum230.translatedRoot
    Elkies28.K28Z008.datum228.exponent Elkies28.K28Z008.datum229.exponent Elkies28.K28Z008.datum230.exponent
    Elkies28.K28Z008.datum228.root Elkies28.K28Z008.datum229.root Elkies28.K28Z008.datum230.root
    55645 55646 55647
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum228 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum228 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum228 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum229 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum229 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum229 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum230 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum230 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum230 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55647, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142909) =
      [(55645, 2), (55646, 2), (55647, 2)])

/-- Fully split scalar CSR row 142910, above 690439. -/
theorem row_142910 : ordinaryPi (FullData.A.row (142910 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 690439) := ⟨Elkies28.K28Z008.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142910 : Fin 149155) 690439
    Elkies28.K28Z008.datum231.translatedRoot Elkies28.K28Z008.datum232.translatedRoot Elkies28.K28Z008.datum233.translatedRoot
    Elkies28.K28Z008.datum231.exponent Elkies28.K28Z008.datum232.exponent Elkies28.K28Z008.datum233.exponent
    Elkies28.K28Z008.datum231.root Elkies28.K28Z008.datum232.root Elkies28.K28Z008.datum233.root
    55648 55649 55650
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum231 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum231 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum231 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum232 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum232 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum232 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum233 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum233 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum233 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55650, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142910) =
      [(55648, 2), (55649, 2), (55650, 2)])

/-- Fully split scalar CSR row 142911, above 690583. -/
theorem row_142911 : ordinaryPi (FullData.A.row (142911 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 690583) := ⟨Elkies28.K28Z008.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142911 : Fin 149155) 690583
    Elkies28.K28Z008.datum240.translatedRoot Elkies28.K28Z008.datum241.translatedRoot Elkies28.K28Z008.datum242.translatedRoot
    Elkies28.K28Z008.datum240.exponent Elkies28.K28Z008.datum241.exponent Elkies28.K28Z008.datum242.exponent
    Elkies28.K28Z008.datum240.root Elkies28.K28Z008.datum241.root Elkies28.K28Z008.datum242.root
    55657 55658 55659
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum240 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum240 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum240 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum241 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum241 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum241 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum242 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum242 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum242 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55659, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142911) =
      [(55657, 2), (55658, 2), (55659, 2)])

/-- Fully split scalar CSR row 142912, above 690589. -/
theorem row_142912 : ordinaryPi (FullData.A.row (142912 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 690589) := ⟨Elkies28.K28Z008.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142912 : Fin 149155) 690589
    Elkies28.K28Z008.datum243.translatedRoot Elkies28.K28Z008.datum244.translatedRoot Elkies28.K28Z008.datum245.translatedRoot
    Elkies28.K28Z008.datum243.exponent Elkies28.K28Z008.datum244.exponent Elkies28.K28Z008.datum245.exponent
    Elkies28.K28Z008.datum243.root Elkies28.K28Z008.datum244.root Elkies28.K28Z008.datum245.root
    55660 55661 55662
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum243 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum243 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum243 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum244 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum244 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum244 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum245 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum245 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum245 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55662, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142912) =
      [(55660, 2), (55661, 2), (55662, 2)])

/-- Fully split scalar CSR row 142913, above 690661. -/
theorem row_142913 : ordinaryPi (FullData.A.row (142913 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 690661) := ⟨Elkies28.K28Z008.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142913 : Fin 149155) 690661
    Elkies28.K28Z008.datum249.translatedRoot Elkies28.K28Z008.datum250.translatedRoot Elkies28.K28Z008.datum251.translatedRoot
    Elkies28.K28Z008.datum249.exponent Elkies28.K28Z008.datum250.exponent Elkies28.K28Z008.datum251.exponent
    Elkies28.K28Z008.datum249.root Elkies28.K28Z008.datum250.root Elkies28.K28Z008.datum251.root
    55666 55667 55668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum249 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum249 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum249 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum250 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum250 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum250 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum251 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum251 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum251 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142913) =
      [(55666, 2), (55667, 2), (55668, 2)])

/-- Fully split scalar CSR row 142914, above 690871. -/
theorem row_142914 : ordinaryPi (FullData.A.row (142914 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 690871) := ⟨Elkies28.K28Z008.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142914 : Fin 149155) 690871
    Elkies28.K28Z008.datum260.translatedRoot Elkies28.K28Z008.datum261.translatedRoot Elkies28.K28Z008.datum262.translatedRoot
    Elkies28.K28Z008.datum260.exponent Elkies28.K28Z008.datum261.exponent Elkies28.K28Z008.datum262.exponent
    Elkies28.K28Z008.datum260.root Elkies28.K28Z008.datum261.root Elkies28.K28Z008.datum262.root
    55677 55678 55679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum260 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum260 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum260 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum261 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum261 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum261 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum262 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum262 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum262 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142914) =
      [(55677, 2), (55678, 2), (55679, 2)])

/-- Fully split scalar CSR row 142915, above 690887. -/
theorem row_142915 : ordinaryPi (FullData.A.row (142915 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 690887) := ⟨Elkies28.K28Z008.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142915 : Fin 149155) 690887
    Elkies28.K28Z008.datum263.translatedRoot Elkies28.K28Z008.datum264.translatedRoot Elkies28.K28Z008.datum265.translatedRoot
    Elkies28.K28Z008.datum263.exponent Elkies28.K28Z008.datum264.exponent Elkies28.K28Z008.datum265.exponent
    Elkies28.K28Z008.datum263.root Elkies28.K28Z008.datum264.root Elkies28.K28Z008.datum265.root
    55680 55681 55682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum263 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum263 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum263 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum264 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum264 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum264 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum265 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum265 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum265 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142915) =
      [(55680, 2), (55681, 2), (55682, 2)])

/-- Fully split scalar CSR row 142916, above 690919. -/
theorem row_142916 : ordinaryPi (FullData.A.row (142916 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 690919) := ⟨Elkies28.K28Z008.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142916 : Fin 149155) 690919
    Elkies28.K28Z008.datum267.translatedRoot Elkies28.K28Z008.datum268.translatedRoot Elkies28.K28Z008.datum269.translatedRoot
    Elkies28.K28Z008.datum267.exponent Elkies28.K28Z008.datum268.exponent Elkies28.K28Z008.datum269.exponent
    Elkies28.K28Z008.datum267.root Elkies28.K28Z008.datum268.root Elkies28.K28Z008.datum269.root
    55684 55685 55686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum267 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum267 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum267 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum268 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum268 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum268 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum269 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum269 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum269 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142916) =
      [(55684, 2), (55685, 2), (55686, 2)])

/-- Fully split scalar CSR row 142917, above 690953. -/
theorem row_142917 : ordinaryPi (FullData.A.row (142917 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 690953) := ⟨Elkies28.K28Z008.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142917 : Fin 149155) 690953
    Elkies28.K28Z008.datum271.translatedRoot Elkies28.K28Z008.datum272.translatedRoot Elkies28.K28Z008.datum273.translatedRoot
    Elkies28.K28Z008.datum271.exponent Elkies28.K28Z008.datum272.exponent Elkies28.K28Z008.datum273.exponent
    Elkies28.K28Z008.datum271.root Elkies28.K28Z008.datum272.root Elkies28.K28Z008.datum273.root
    55688 55689 55690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum271 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum271 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum271 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum272 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum272 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum272 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum273 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum273 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum273 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142917) =
      [(55688, 2), (55689, 2), (55690, 2)])

/-- Fully split scalar CSR row 142918, above 691151. -/
theorem row_142918 : ordinaryPi (FullData.A.row (142918 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 691151) := ⟨Elkies28.K28Z008.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142918 : Fin 149155) 691151
    Elkies28.K28Z008.datum283.translatedRoot Elkies28.K28Z008.datum284.translatedRoot Elkies28.K28Z008.datum285.translatedRoot
    Elkies28.K28Z008.datum283.exponent Elkies28.K28Z008.datum284.exponent Elkies28.K28Z008.datum285.exponent
    Elkies28.K28Z008.datum283.root Elkies28.K28Z008.datum284.root Elkies28.K28Z008.datum285.root
    55700 55701 55702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum283 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum283 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum283 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum284 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum284 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum284 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum285 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum285 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum285 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142918) =
      [(55700, 2), (55701, 2), (55702, 2)])

/-- Fully split scalar CSR row 142919, above 691183. -/
theorem row_142919 : ordinaryPi (FullData.A.row (142919 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 691183) := ⟨Elkies28.K28Z008.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142919 : Fin 149155) 691183
    Elkies28.K28Z008.datum287.translatedRoot Elkies28.K28Z008.datum288.translatedRoot Elkies28.K28Z008.datum289.translatedRoot
    Elkies28.K28Z008.datum287.exponent Elkies28.K28Z008.datum288.exponent Elkies28.K28Z008.datum289.exponent
    Elkies28.K28Z008.datum287.root Elkies28.K28Z008.datum288.root Elkies28.K28Z008.datum289.root
    55704 55705 55706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum287 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum287 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum287 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum288 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum288 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum288 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum289 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum289 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum289 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142919) =
      [(55704, 2), (55705, 2), (55706, 2)])

/-- Fully split scalar CSR row 142920, above 691309. -/
theorem row_142920 : ordinaryPi (FullData.A.row (142920 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 691309) := ⟨Elkies28.K28Z008.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142920 : Fin 149155) 691309
    Elkies28.K28Z008.datum294.translatedRoot Elkies28.K28Z008.datum295.translatedRoot Elkies28.K28Z008.datum296.translatedRoot
    Elkies28.K28Z008.datum294.exponent Elkies28.K28Z008.datum295.exponent Elkies28.K28Z008.datum296.exponent
    Elkies28.K28Z008.datum294.root Elkies28.K28Z008.datum295.root Elkies28.K28Z008.datum296.root
    55711 55712 55713
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum294 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum294 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum294 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum295 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum295 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum295 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum296 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum296 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum296 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55713, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142920) =
      [(55711, 2), (55712, 2), (55713, 2)])

/-- Fully split scalar CSR row 142921, above 691343. -/
theorem row_142921 : ordinaryPi (FullData.A.row (142921 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 691343) := ⟨Elkies28.K28Z008.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142921 : Fin 149155) 691343
    Elkies28.K28Z008.datum298.translatedRoot Elkies28.K28Z008.datum299.translatedRoot Elkies28.K28Z008.datum300.translatedRoot
    Elkies28.K28Z008.datum298.exponent Elkies28.K28Z008.datum299.exponent Elkies28.K28Z008.datum300.exponent
    Elkies28.K28Z008.datum298.root Elkies28.K28Z008.datum299.root Elkies28.K28Z008.datum300.root
    55715 55716 55717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum298 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum298 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum298 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum299 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum299 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum299 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum300 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum300 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum300 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142921) =
      [(55715, 2), (55716, 2), (55717, 2)])

/-- Fully split scalar CSR row 142922, above 691409. -/
theorem row_142922 : ordinaryPi (FullData.A.row (142922 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 691409) := ⟨Elkies28.K28Z008.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142922 : Fin 149155) 691409
    Elkies28.K28Z008.datum304.translatedRoot Elkies28.K28Z008.datum305.translatedRoot Elkies28.K28Z008.datum306.translatedRoot
    Elkies28.K28Z008.datum304.exponent Elkies28.K28Z008.datum305.exponent Elkies28.K28Z008.datum306.exponent
    Elkies28.K28Z008.datum304.root Elkies28.K28Z008.datum305.root Elkies28.K28Z008.datum306.root
    55721 55722 55723
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum304 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum304 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum304 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum305 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum305 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum305 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum306 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum306 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum306 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55723, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142922) =
      [(55721, 2), (55722, 2), (55723, 2)])

/-- Fully split scalar CSR row 142923, above 691489. -/
theorem row_142923 : ordinaryPi (FullData.A.row (142923 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 691489) := ⟨Elkies28.K28Z008.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142923 : Fin 149155) 691489
    Elkies28.K28Z008.datum308.translatedRoot Elkies28.K28Z008.datum309.translatedRoot Elkies28.K28Z008.datum310.translatedRoot
    Elkies28.K28Z008.datum308.exponent Elkies28.K28Z008.datum309.exponent Elkies28.K28Z008.datum310.exponent
    Elkies28.K28Z008.datum308.root Elkies28.K28Z008.datum309.root Elkies28.K28Z008.datum310.root
    55725 55726 55727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum308 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum308 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum308 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum309 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum309 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum309 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum310 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum310 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum310 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142923) =
      [(55725, 2), (55726, 2), (55727, 2)])

/-- Fully split scalar CSR row 142924, above 691499. -/
theorem row_142924 : ordinaryPi (FullData.A.row (142924 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 691499) := ⟨Elkies28.K28Z008.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142924 : Fin 149155) 691499
    Elkies28.K28Z008.datum311.translatedRoot Elkies28.K28Z008.datum312.translatedRoot Elkies28.K28Z008.datum313.translatedRoot
    Elkies28.K28Z008.datum311.exponent Elkies28.K28Z008.datum312.exponent Elkies28.K28Z008.datum313.exponent
    Elkies28.K28Z008.datum311.root Elkies28.K28Z008.datum312.root Elkies28.K28Z008.datum313.root
    55728 55729 55730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum311 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum311 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum311 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum312 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum312 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum312 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum313 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum313 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum313 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142924) =
      [(55728, 2), (55729, 2), (55730, 2)])

/-- Fully split scalar CSR row 142925, above 691687. -/
theorem row_142925 : ordinaryPi (FullData.A.row (142925 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 691687) := ⟨Elkies28.K28Z008.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142925 : Fin 149155) 691687
    Elkies28.K28Z008.datum320.translatedRoot Elkies28.K28Z008.datum321.translatedRoot Elkies28.K28Z008.datum322.translatedRoot
    Elkies28.K28Z008.datum320.exponent Elkies28.K28Z008.datum321.exponent Elkies28.K28Z008.datum322.exponent
    Elkies28.K28Z008.datum320.root Elkies28.K28Z008.datum321.root Elkies28.K28Z008.datum322.root
    55737 55738 55739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum320 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum320 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum320 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum321 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum321 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum321 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum322 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum322 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum322 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142925) =
      [(55737, 2), (55738, 2), (55739, 2)])

/-- Fully split scalar CSR row 142926, above 691697. -/
theorem row_142926 : ordinaryPi (FullData.A.row (142926 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 691697) := ⟨Elkies28.K28Z008.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142926 : Fin 149155) 691697
    Elkies28.K28Z008.datum323.translatedRoot Elkies28.K28Z008.datum324.translatedRoot Elkies28.K28Z008.datum325.translatedRoot
    Elkies28.K28Z008.datum323.exponent Elkies28.K28Z008.datum324.exponent Elkies28.K28Z008.datum325.exponent
    Elkies28.K28Z008.datum323.root Elkies28.K28Z008.datum324.root Elkies28.K28Z008.datum325.root
    55740 55741 55742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum323 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum323 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum323 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum324 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum324 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum324 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum325 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum325 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum325 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142926) =
      [(55740, 2), (55741, 2), (55742, 2)])

/-- Fully split scalar CSR row 142927, above 691709. -/
theorem row_142927 : ordinaryPi (FullData.A.row (142927 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 691709) := ⟨Elkies28.K28Z008.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142927 : Fin 149155) 691709
    Elkies28.K28Z008.datum326.translatedRoot Elkies28.K28Z008.datum327.translatedRoot Elkies28.K28Z008.datum328.translatedRoot
    Elkies28.K28Z008.datum326.exponent Elkies28.K28Z008.datum327.exponent Elkies28.K28Z008.datum328.exponent
    Elkies28.K28Z008.datum326.root Elkies28.K28Z008.datum327.root Elkies28.K28Z008.datum328.root
    55743 55744 55745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum326 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum326 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum326 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum327 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum327 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum327 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum328 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum328 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum328 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142927) =
      [(55743, 2), (55744, 2), (55745, 2)])

/-- Fully split scalar CSR row 142928, above 691891. -/
theorem row_142928 : ordinaryPi (FullData.A.row (142928 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 691891) := ⟨Elkies28.K28Z008.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142928 : Fin 149155) 691891
    Elkies28.K28Z008.datum340.translatedRoot Elkies28.K28Z008.datum341.translatedRoot Elkies28.K28Z008.datum342.translatedRoot
    Elkies28.K28Z008.datum340.exponent Elkies28.K28Z008.datum341.exponent Elkies28.K28Z008.datum342.exponent
    Elkies28.K28Z008.datum340.root Elkies28.K28Z008.datum341.root Elkies28.K28Z008.datum342.root
    55757 55758 55759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum340 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum340 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum340 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum341 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum341 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum341 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum342 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum342 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum342 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142928) =
      [(55757, 2), (55758, 2), (55759, 2)])

/-- Fully split scalar CSR row 142929, above 691897. -/
theorem row_142929 : ordinaryPi (FullData.A.row (142929 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 691897) := ⟨Elkies28.K28Z008.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142929 : Fin 149155) 691897
    Elkies28.K28Z008.datum343.translatedRoot Elkies28.K28Z008.datum344.translatedRoot Elkies28.K28Z008.datum345.translatedRoot
    Elkies28.K28Z008.datum343.exponent Elkies28.K28Z008.datum344.exponent Elkies28.K28Z008.datum345.exponent
    Elkies28.K28Z008.datum343.root Elkies28.K28Z008.datum344.root Elkies28.K28Z008.datum345.root
    55760 55761 55762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum343 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum343 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum343 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum344 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum344 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum344 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum345 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum345 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum345 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142929) =
      [(55760, 2), (55761, 2), (55762, 2)])

/-- Fully split scalar CSR row 142930, above 691919. -/
theorem row_142930 : ordinaryPi (FullData.A.row (142930 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 691919) := ⟨Elkies28.K28Z008.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142930 : Fin 149155) 691919
    Elkies28.K28Z008.datum347.translatedRoot Elkies28.K28Z008.datum348.translatedRoot Elkies28.K28Z008.datum349.translatedRoot
    Elkies28.K28Z008.datum347.exponent Elkies28.K28Z008.datum348.exponent Elkies28.K28Z008.datum349.exponent
    Elkies28.K28Z008.datum347.root Elkies28.K28Z008.datum348.root Elkies28.K28Z008.datum349.root
    55764 55765 55766
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum347 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum347 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum347 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum348 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum348 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum348 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum349 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum349 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum349 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55766, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142930) =
      [(55764, 2), (55765, 2), (55766, 2)])

/-- Fully split scalar CSR row 142931, above 691997. -/
theorem row_142931 : ordinaryPi (FullData.A.row (142931 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 691997) := ⟨Elkies28.K28Z008.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142931 : Fin 149155) 691997
    Elkies28.K28Z008.datum352.translatedRoot Elkies28.K28Z008.datum353.translatedRoot Elkies28.K28Z008.datum354.translatedRoot
    Elkies28.K28Z008.datum352.exponent Elkies28.K28Z008.datum353.exponent Elkies28.K28Z008.datum354.exponent
    Elkies28.K28Z008.datum352.root Elkies28.K28Z008.datum353.root Elkies28.K28Z008.datum354.root
    55769 55770 55771
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum352 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum352 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum352 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum353 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum353 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum353 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum354 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum354 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum354 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55771, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142931) =
      [(55769, 2), (55770, 2), (55771, 2)])

/-- Fully split scalar CSR row 142932, above 692051. -/
theorem row_142932 : ordinaryPi (FullData.A.row (142932 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 692051) := ⟨Elkies28.K28Z008.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142932 : Fin 149155) 692051
    Elkies28.K28Z008.datum356.translatedRoot Elkies28.K28Z008.datum357.translatedRoot Elkies28.K28Z008.datum358.translatedRoot
    Elkies28.K28Z008.datum356.exponent Elkies28.K28Z008.datum357.exponent Elkies28.K28Z008.datum358.exponent
    Elkies28.K28Z008.datum356.root Elkies28.K28Z008.datum357.root Elkies28.K28Z008.datum358.root
    55773 55774 55775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum356 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum356 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum356 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum357 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum357 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum357 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum358 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum358 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum358 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142932) =
      [(55773, 2), (55774, 2), (55775, 2)])

/-- Fully split scalar CSR row 142933, above 692089. -/
theorem row_142933 : ordinaryPi (FullData.A.row (142933 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 692089) := ⟨Elkies28.K28Z008.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142933 : Fin 149155) 692089
    Elkies28.K28Z008.datum360.translatedRoot Elkies28.K28Z008.datum361.translatedRoot Elkies28.K28Z008.datum362.translatedRoot
    Elkies28.K28Z008.datum360.exponent Elkies28.K28Z008.datum361.exponent Elkies28.K28Z008.datum362.exponent
    Elkies28.K28Z008.datum360.root Elkies28.K28Z008.datum361.root Elkies28.K28Z008.datum362.root
    55777 55778 55779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum360 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum360 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum360 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum361 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum361 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum361 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum362 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum362 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum362 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142933) =
      [(55777, 2), (55778, 2), (55779, 2)])

/-- Fully split scalar CSR row 142934, above 692299. -/
theorem row_142934 : ordinaryPi (FullData.A.row (142934 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 692299) := ⟨Elkies28.K28Z008.datum373.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142934 : Fin 149155) 692299
    Elkies28.K28Z008.datum373.translatedRoot Elkies28.K28Z008.datum374.translatedRoot Elkies28.K28Z008.datum375.translatedRoot
    Elkies28.K28Z008.datum373.exponent Elkies28.K28Z008.datum374.exponent Elkies28.K28Z008.datum375.exponent
    Elkies28.K28Z008.datum373.root Elkies28.K28Z008.datum374.root Elkies28.K28Z008.datum375.root
    55790 55791 55792
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum373 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum373 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum373 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum374 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum374 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum374 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum375 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum375 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum375 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55792, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142934) =
      [(55790, 2), (55791, 2), (55792, 2)])

/-- Fully split scalar CSR row 142935, above 692389. -/
theorem row_142935 : ordinaryPi (FullData.A.row (142935 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 692389) := ⟨Elkies28.K28Z008.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142935 : Fin 149155) 692389
    Elkies28.K28Z008.datum382.translatedRoot Elkies28.K28Z008.datum383.translatedRoot Elkies28.K28Z008.datum384.translatedRoot
    Elkies28.K28Z008.datum382.exponent Elkies28.K28Z008.datum383.exponent Elkies28.K28Z008.datum384.exponent
    Elkies28.K28Z008.datum382.root Elkies28.K28Z008.datum383.root Elkies28.K28Z008.datum384.root
    55799 55800 55801
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum382 ∈ Elkies28.K28C278.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum382 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum382 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum383 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum383 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum383 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum384 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum384 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum384 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55801, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142935) =
      [(55799, 2), (55800, 2), (55801, 2)])

/-- Fully split scalar CSR row 142936, above 692401. -/
theorem row_142936 : ordinaryPi (FullData.A.row (142936 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 692401) := ⟨Elkies28.K28Z008.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142936 : Fin 149155) 692401
    Elkies28.K28Z008.datum386.translatedRoot Elkies28.K28Z008.datum387.translatedRoot Elkies28.K28Z008.datum388.translatedRoot
    Elkies28.K28Z008.datum386.exponent Elkies28.K28Z008.datum387.exponent Elkies28.K28Z008.datum388.exponent
    Elkies28.K28Z008.datum386.root Elkies28.K28Z008.datum387.root Elkies28.K28Z008.datum388.root
    55803 55804 55805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum386 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum386 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum386 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum387 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum387 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum387 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum388 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum388 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum388 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142936) =
      [(55803, 2), (55804, 2), (55805, 2)])

/-- Fully split scalar CSR row 142937, above 692407. -/
theorem row_142937 : ordinaryPi (FullData.A.row (142937 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 692407) := ⟨Elkies28.K28Z008.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142937 : Fin 149155) 692407
    Elkies28.K28Z008.datum389.translatedRoot Elkies28.K28Z008.datum390.translatedRoot Elkies28.K28Z008.datum391.translatedRoot
    Elkies28.K28Z008.datum389.exponent Elkies28.K28Z008.datum390.exponent Elkies28.K28Z008.datum391.exponent
    Elkies28.K28Z008.datum389.root Elkies28.K28Z008.datum390.root Elkies28.K28Z008.datum391.root
    55806 55807 55808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum389 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum389 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum389 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum390 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum390 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum390 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum391 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum391 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum391 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142937) =
      [(55806, 2), (55807, 2), (55808, 2)])

/-- Fully split scalar CSR row 142938, above 692539. -/
theorem row_142938 : ordinaryPi (FullData.A.row (142938 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 692539) := ⟨Elkies28.K28Z008.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142938 : Fin 149155) 692539
    Elkies28.K28Z008.datum398.translatedRoot Elkies28.K28Z008.datum399.translatedRoot Elkies28.K28Z008.datum400.translatedRoot
    Elkies28.K28Z008.datum398.exponent Elkies28.K28Z008.datum399.exponent Elkies28.K28Z008.datum400.exponent
    Elkies28.K28Z008.datum398.root Elkies28.K28Z008.datum399.root Elkies28.K28Z008.datum400.root
    55815 55816 55817
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum398 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum398 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum398 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum399 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum399 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum399 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum400 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum400 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum400 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55817, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142938) =
      [(55815, 2), (55816, 2), (55817, 2)])

/-- Fully split scalar CSR row 142939, above 692581. -/
theorem row_142939 : ordinaryPi (FullData.A.row (142939 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 692581) := ⟨Elkies28.K28Z008.datum402.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142939 : Fin 149155) 692581
    Elkies28.K28Z008.datum402.translatedRoot Elkies28.K28Z008.datum403.translatedRoot Elkies28.K28Z008.datum404.translatedRoot
    Elkies28.K28Z008.datum402.exponent Elkies28.K28Z008.datum403.exponent Elkies28.K28Z008.datum404.exponent
    Elkies28.K28Z008.datum402.root Elkies28.K28Z008.datum403.root Elkies28.K28Z008.datum404.root
    55819 55820 55821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum402 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum402 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum402 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum403 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum403 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum403 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum404 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum404 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum404 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142939) =
      [(55819, 2), (55820, 2), (55821, 2)])

/-- Fully split scalar CSR row 142940, above 692821. -/
theorem row_142940 : ordinaryPi (FullData.A.row (142940 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 692821) := ⟨Elkies28.K28Z008.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142940 : Fin 149155) 692821
    Elkies28.K28Z008.datum415.translatedRoot Elkies28.K28Z008.datum416.translatedRoot Elkies28.K28Z008.datum417.translatedRoot
    Elkies28.K28Z008.datum415.exponent Elkies28.K28Z008.datum416.exponent Elkies28.K28Z008.datum417.exponent
    Elkies28.K28Z008.datum415.root Elkies28.K28Z008.datum416.root Elkies28.K28Z008.datum417.root
    55832 55833 55834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum415 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum415 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum415 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum416 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum416 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum416 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum417 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum417 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum417 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142940) =
      [(55832, 2), (55833, 2), (55834, 2)])

/-- Fully split scalar CSR row 142941, above 692851. -/
theorem row_142941 : ordinaryPi (FullData.A.row (142941 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 692851) := ⟨Elkies28.K28Z008.datum418.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142941 : Fin 149155) 692851
    Elkies28.K28Z008.datum418.translatedRoot Elkies28.K28Z008.datum419.translatedRoot Elkies28.K28Z008.datum420.translatedRoot
    Elkies28.K28Z008.datum418.exponent Elkies28.K28Z008.datum419.exponent Elkies28.K28Z008.datum420.exponent
    Elkies28.K28Z008.datum418.root Elkies28.K28Z008.datum419.root Elkies28.K28Z008.datum420.root
    55835 55836 55837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum418 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum418 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum418 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum419 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum419 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum419 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum420 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum420 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum420 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142941) =
      [(55835, 2), (55836, 2), (55837, 2)])

/-- Fully split scalar CSR row 142942, above 692917. -/
theorem row_142942 : ordinaryPi (FullData.A.row (142942 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 692917) := ⟨Elkies28.K28Z008.datum421.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142942 : Fin 149155) 692917
    Elkies28.K28Z008.datum421.translatedRoot Elkies28.K28Z008.datum422.translatedRoot Elkies28.K28Z008.datum423.translatedRoot
    Elkies28.K28Z008.datum421.exponent Elkies28.K28Z008.datum422.exponent Elkies28.K28Z008.datum423.exponent
    Elkies28.K28Z008.datum421.root Elkies28.K28Z008.datum422.root Elkies28.K28Z008.datum423.root
    55838 55839 55840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum421 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum421 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum421 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum422 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum422 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum422 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum423 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum423 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum423 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142942) =
      [(55838, 2), (55839, 2), (55840, 2)])

/-- Fully split scalar CSR row 142943, above 693097. -/
theorem row_142943 : ordinaryPi (FullData.A.row (142943 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 693097) := ⟨Elkies28.K28Z008.datum431.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142943 : Fin 149155) 693097
    Elkies28.K28Z008.datum431.translatedRoot Elkies28.K28Z008.datum432.translatedRoot Elkies28.K28Z008.datum433.translatedRoot
    Elkies28.K28Z008.datum431.exponent Elkies28.K28Z008.datum432.exponent Elkies28.K28Z008.datum433.exponent
    Elkies28.K28Z008.datum431.root Elkies28.K28Z008.datum432.root Elkies28.K28Z008.datum433.root
    55848 55849 55850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum431 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum431 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum431 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum432 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum432 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum432 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum433 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum433 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum433 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142943) =
      [(55848, 2), (55849, 2), (55850, 2)])

/-- Fully split scalar CSR row 142944, above 693283. -/
theorem row_142944 : ordinaryPi (FullData.A.row (142944 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 693283) := ⟨Elkies28.K28Z008.datum441.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142944 : Fin 149155) 693283
    Elkies28.K28Z008.datum441.translatedRoot Elkies28.K28Z008.datum442.translatedRoot Elkies28.K28Z008.datum443.translatedRoot
    Elkies28.K28Z008.datum441.exponent Elkies28.K28Z008.datum442.exponent Elkies28.K28Z008.datum443.exponent
    Elkies28.K28Z008.datum441.root Elkies28.K28Z008.datum442.root Elkies28.K28Z008.datum443.root
    55858 55859 55860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum441 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum441 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum441 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum442 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum442 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum442 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum443 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum443 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum443 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142944) =
      [(55858, 2), (55859, 2), (55860, 2)])

/-- Fully split scalar CSR row 142945, above 693607. -/
theorem row_142945 : ordinaryPi (FullData.A.row (142945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 693607) := ⟨Elkies28.K28Z008.datum456.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142945 : Fin 149155) 693607
    Elkies28.K28Z008.datum456.translatedRoot Elkies28.K28Z008.datum457.translatedRoot Elkies28.K28Z008.datum458.translatedRoot
    Elkies28.K28Z008.datum456.exponent Elkies28.K28Z008.datum457.exponent Elkies28.K28Z008.datum458.exponent
    Elkies28.K28Z008.datum456.root Elkies28.K28Z008.datum457.root Elkies28.K28Z008.datum458.root
    55873 55874 55875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum456 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum456 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum456 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum457 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum457 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum457 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum458 ∈ Elkies28.K28C279.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum458 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum458 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142945) =
      [(55873, 2), (55874, 2), (55875, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
