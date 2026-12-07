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
/-- Fully split scalar CSR row 139746, above 435247. -/
theorem row_139746 : ordinaryPi (FullData.A.row (139746 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435247) := ⟨Elkies28.K28Q047.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139746 : Fin 149155) 435247
    Elkies28.K28Q047.datum322.translatedRoot Elkies28.K28Q047.datum323.translatedRoot Elkies28.K28Q047.datum324.translatedRoot
    Elkies28.K28Q047.datum322.exponent Elkies28.K28Q047.datum323.exponent Elkies28.K28Q047.datum324.exponent
    Elkies28.K28Q047.datum322.root Elkies28.K28Q047.datum323.root Elkies28.K28Q047.datum324.root
    36539 36540 36541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum322 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum322 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum323 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum323 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum324 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum324 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139746) =
      [(36539, 2), (36540, 2), (36541, 2)])

/-- Fully split scalar CSR row 139747, above 435287. -/
theorem row_139747 : ordinaryPi (FullData.A.row (139747 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435287) := ⟨Elkies28.K28Q047.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139747 : Fin 149155) 435287
    Elkies28.K28Q047.datum328.translatedRoot Elkies28.K28Q047.datum329.translatedRoot Elkies28.K28Q047.datum330.translatedRoot
    Elkies28.K28Q047.datum328.exponent Elkies28.K28Q047.datum329.exponent Elkies28.K28Q047.datum330.exponent
    Elkies28.K28Q047.datum328.root Elkies28.K28Q047.datum329.root Elkies28.K28Q047.datum330.root
    36545 36546 36547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum328 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum328 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum329 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum329 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum330 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum330 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139747) =
      [(36545, 2), (36546, 2), (36547, 2)])

/-- Fully split scalar CSR row 139748, above 435427. -/
theorem row_139748 : ordinaryPi (FullData.A.row (139748 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435427) := ⟨Elkies28.K28Q047.datum337.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139748 : Fin 149155) 435427
    Elkies28.K28Q047.datum337.translatedRoot Elkies28.K28Q047.datum338.translatedRoot Elkies28.K28Q047.datum339.translatedRoot
    Elkies28.K28Q047.datum337.exponent Elkies28.K28Q047.datum338.exponent Elkies28.K28Q047.datum339.exponent
    Elkies28.K28Q047.datum337.root Elkies28.K28Q047.datum338.root Elkies28.K28Q047.datum339.root
    36554 36555 36556
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum337 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum337 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum338 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum338 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum338 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum339 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum339 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum339 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36556, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139748) =
      [(36554, 2), (36555, 2), (36556, 2)])

/-- Fully split scalar CSR row 139749, above 435529. -/
theorem row_139749 : ordinaryPi (FullData.A.row (139749 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435529) := ⟨Elkies28.K28Q047.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139749 : Fin 149155) 435529
    Elkies28.K28Q047.datum343.translatedRoot Elkies28.K28Q047.datum344.translatedRoot Elkies28.K28Q047.datum345.translatedRoot
    Elkies28.K28Q047.datum343.exponent Elkies28.K28Q047.datum344.exponent Elkies28.K28Q047.datum345.exponent
    Elkies28.K28Q047.datum343.root Elkies28.K28Q047.datum344.root Elkies28.K28Q047.datum345.root
    36560 36561 36562
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum343 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum343 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum344 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum344 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum345 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum345 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36562, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139749) =
      [(36560, 2), (36561, 2), (36562, 2)])

/-- Fully split scalar CSR row 139750, above 435583. -/
theorem row_139750 : ordinaryPi (FullData.A.row (139750 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435583) := ⟨Elkies28.K28Q047.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139750 : Fin 149155) 435583
    Elkies28.K28Q047.datum352.translatedRoot Elkies28.K28Q047.datum353.translatedRoot Elkies28.K28Q047.datum354.translatedRoot
    Elkies28.K28Q047.datum352.exponent Elkies28.K28Q047.datum353.exponent Elkies28.K28Q047.datum354.exponent
    Elkies28.K28Q047.datum352.root Elkies28.K28Q047.datum353.root Elkies28.K28Q047.datum354.root
    36569 36570 36571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum352 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum352 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum353 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum353 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum353 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum354 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum354 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum354 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139750) =
      [(36569, 2), (36570, 2), (36571, 2)])

/-- Fully split scalar CSR row 139751, above 435593. -/
theorem row_139751 : ordinaryPi (FullData.A.row (139751 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435593) := ⟨Elkies28.K28Q047.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139751 : Fin 149155) 435593
    Elkies28.K28Q047.datum355.translatedRoot Elkies28.K28Q047.datum356.translatedRoot Elkies28.K28Q047.datum357.translatedRoot
    Elkies28.K28Q047.datum355.exponent Elkies28.K28Q047.datum356.exponent Elkies28.K28Q047.datum357.exponent
    Elkies28.K28Q047.datum355.root Elkies28.K28Q047.datum356.root Elkies28.K28Q047.datum357.root
    36572 36573 36574
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum355 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum355 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum356 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum356 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum357 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum357 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36574, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139751) =
      [(36572, 2), (36573, 2), (36574, 2)])

/-- Fully split scalar CSR row 139752, above 435623. -/
theorem row_139752 : ordinaryPi (FullData.A.row (139752 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435623) := ⟨Elkies28.K28Q047.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139752 : Fin 149155) 435623
    Elkies28.K28Q047.datum359.translatedRoot Elkies28.K28Q047.datum360.translatedRoot Elkies28.K28Q047.datum361.translatedRoot
    Elkies28.K28Q047.datum359.exponent Elkies28.K28Q047.datum360.exponent Elkies28.K28Q047.datum361.exponent
    Elkies28.K28Q047.datum359.root Elkies28.K28Q047.datum360.root Elkies28.K28Q047.datum361.root
    36576 36577 36578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum359 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum359 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum360 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum360 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum361 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum361 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139752) =
      [(36576, 2), (36577, 2), (36578, 2)])

/-- Fully split scalar CSR row 139753, above 435679. -/
theorem row_139753 : ordinaryPi (FullData.A.row (139753 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435679) := ⟨Elkies28.K28Q047.datum365.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139753 : Fin 149155) 435679
    Elkies28.K28Q047.datum365.translatedRoot Elkies28.K28Q047.datum366.translatedRoot Elkies28.K28Q047.datum367.translatedRoot
    Elkies28.K28Q047.datum365.exponent Elkies28.K28Q047.datum366.exponent Elkies28.K28Q047.datum367.exponent
    Elkies28.K28Q047.datum365.root Elkies28.K28Q047.datum366.root Elkies28.K28Q047.datum367.root
    36582 36583 36584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum365 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum365 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum365 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum366 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum366 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum366 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum367 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum367 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum367 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139753) =
      [(36582, 2), (36583, 2), (36584, 2)])

/-- Fully split scalar CSR row 139754, above 435733. -/
theorem row_139754 : ordinaryPi (FullData.A.row (139754 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435733) := ⟨Elkies28.K28Q047.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139754 : Fin 149155) 435733
    Elkies28.K28Q047.datum369.translatedRoot Elkies28.K28Q047.datum370.translatedRoot Elkies28.K28Q047.datum371.translatedRoot
    Elkies28.K28Q047.datum369.exponent Elkies28.K28Q047.datum370.exponent Elkies28.K28Q047.datum371.exponent
    Elkies28.K28Q047.datum369.root Elkies28.K28Q047.datum370.root Elkies28.K28Q047.datum371.root
    36586 36587 36588
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum369 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum369 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum369 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum370 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum370 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum370 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum371 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum371 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36588, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139754) =
      [(36586, 2), (36587, 2), (36588, 2)])

/-- Fully split scalar CSR row 139755, above 435769. -/
theorem row_139755 : ordinaryPi (FullData.A.row (139755 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435769) := ⟨Elkies28.K28Q047.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139755 : Fin 149155) 435769
    Elkies28.K28Q047.datum372.translatedRoot Elkies28.K28Q047.datum373.translatedRoot Elkies28.K28Q047.datum374.translatedRoot
    Elkies28.K28Q047.datum372.exponent Elkies28.K28Q047.datum373.exponent Elkies28.K28Q047.datum374.exponent
    Elkies28.K28Q047.datum372.root Elkies28.K28Q047.datum373.root Elkies28.K28Q047.datum374.root
    36589 36590 36591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum372 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum372 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum373 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum373 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum374 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum374 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum374 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139755) =
      [(36589, 2), (36590, 2), (36591, 2)])

/-- Fully split scalar CSR row 139756, above 435913. -/
theorem row_139756 : ordinaryPi (FullData.A.row (139756 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435913) := ⟨Elkies28.K28Q047.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139756 : Fin 149155) 435913
    Elkies28.K28Q047.datum381.translatedRoot Elkies28.K28Q047.datum382.translatedRoot Elkies28.K28Q047.datum383.translatedRoot
    Elkies28.K28Q047.datum381.exponent Elkies28.K28Q047.datum382.exponent Elkies28.K28Q047.datum383.exponent
    Elkies28.K28Q047.datum381.root Elkies28.K28Q047.datum382.root Elkies28.K28Q047.datum383.root
    36598 36599 36600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum381 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum381 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum382 ∈ Elkies28.K28C182.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum382 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum383 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum383 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139756) =
      [(36598, 2), (36599, 2), (36600, 2)])

/-- Fully split scalar CSR row 139757, above 435947. -/
theorem row_139757 : ordinaryPi (FullData.A.row (139757 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 435947) := ⟨Elkies28.K28Q047.datum385.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139757 : Fin 149155) 435947
    Elkies28.K28Q047.datum385.translatedRoot Elkies28.K28Q047.datum386.translatedRoot Elkies28.K28Q047.datum387.translatedRoot
    Elkies28.K28Q047.datum385.exponent Elkies28.K28Q047.datum386.exponent Elkies28.K28Q047.datum387.exponent
    Elkies28.K28Q047.datum385.root Elkies28.K28Q047.datum386.root Elkies28.K28Q047.datum387.root
    36602 36603 36604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum385 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum385 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum386 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum386 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum387 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum387 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum387 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139757) =
      [(36602, 2), (36603, 2), (36604, 2)])

/-- Fully split scalar CSR row 139758, above 436013. -/
theorem row_139758 : ordinaryPi (FullData.A.row (139758 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 436013) := ⟨Elkies28.K28Q047.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139758 : Fin 149155) 436013
    Elkies28.K28Q047.datum390.translatedRoot Elkies28.K28Q047.datum391.translatedRoot Elkies28.K28Q047.datum392.translatedRoot
    Elkies28.K28Q047.datum390.exponent Elkies28.K28Q047.datum391.exponent Elkies28.K28Q047.datum392.exponent
    Elkies28.K28Q047.datum390.root Elkies28.K28Q047.datum391.root Elkies28.K28Q047.datum392.root
    36607 36608 36609
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum390 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum390 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum391 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum391 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum392 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum392 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum392 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36609, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139758) =
      [(36607, 2), (36608, 2), (36609, 2)])

/-- Fully split scalar CSR row 139759, above 436081. -/
theorem row_139759 : ordinaryPi (FullData.A.row (139759 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 436081) := ⟨Elkies28.K28Q047.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139759 : Fin 149155) 436081
    Elkies28.K28Q047.datum394.translatedRoot Elkies28.K28Q047.datum395.translatedRoot Elkies28.K28Q047.datum396.translatedRoot
    Elkies28.K28Q047.datum394.exponent Elkies28.K28Q047.datum395.exponent Elkies28.K28Q047.datum396.exponent
    Elkies28.K28Q047.datum394.root Elkies28.K28Q047.datum395.root Elkies28.K28Q047.datum396.root
    36611 36612 36613
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum394 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum394 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum394 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum395 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum395 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum395 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum396 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum396 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum396 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36613, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139759) =
      [(36611, 2), (36612, 2), (36613, 2)])

/-- Fully split scalar CSR row 139760, above 436097. -/
theorem row_139760 : ordinaryPi (FullData.A.row (139760 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 436097) := ⟨Elkies28.K28Q047.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139760 : Fin 149155) 436097
    Elkies28.K28Q047.datum398.translatedRoot Elkies28.K28Q047.datum399.translatedRoot Elkies28.K28Q048.datum000.translatedRoot
    Elkies28.K28Q047.datum398.exponent Elkies28.K28Q047.datum399.exponent Elkies28.K28Q048.datum000.exponent
    Elkies28.K28Q047.datum398.root Elkies28.K28Q047.datum399.root Elkies28.K28Q048.datum000.root
    36615 36616 36617
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum398 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum398 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum399 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum399 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum000 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum000 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum000 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36617, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139760) =
      [(36615, 2), (36616, 2), (36617, 2)])

/-- Fully split scalar CSR row 139761, above 436279. -/
theorem row_139761 : ordinaryPi (FullData.A.row (139761 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 436279) := ⟨Elkies28.K28Q048.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139761 : Fin 149155) 436279
    Elkies28.K28Q048.datum004.translatedRoot Elkies28.K28Q048.datum005.translatedRoot Elkies28.K28Q048.datum006.translatedRoot
    Elkies28.K28Q048.datum004.exponent Elkies28.K28Q048.datum005.exponent Elkies28.K28Q048.datum006.exponent
    Elkies28.K28Q048.datum004.root Elkies28.K28Q048.datum005.root Elkies28.K28Q048.datum006.root
    36621 36622 36623
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum004 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum004 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum004 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum005 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum005 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum005 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum006 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum006 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum006 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36623, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139761) =
      [(36621, 2), (36622, 2), (36623, 2)])

/-- Fully split scalar CSR row 139762, above 436283. -/
theorem row_139762 : ordinaryPi (FullData.A.row (139762 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 436283) := ⟨Elkies28.K28Q048.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139762 : Fin 149155) 436283
    Elkies28.K28Q048.datum007.translatedRoot Elkies28.K28Q048.datum008.translatedRoot Elkies28.K28Q048.datum009.translatedRoot
    Elkies28.K28Q048.datum007.exponent Elkies28.K28Q048.datum008.exponent Elkies28.K28Q048.datum009.exponent
    Elkies28.K28Q048.datum007.root Elkies28.K28Q048.datum008.root Elkies28.K28Q048.datum009.root
    36624 36625 36626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum007 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum007 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum008 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum008 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum009 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum009 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139762) =
      [(36624, 2), (36625, 2), (36626, 2)])

/-- Fully split scalar CSR row 139763, above 436417. -/
theorem row_139763 : ordinaryPi (FullData.A.row (139763 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 436417) := ⟨Elkies28.K28Q048.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139763 : Fin 149155) 436417
    Elkies28.K28Q048.datum014.translatedRoot Elkies28.K28Q048.datum015.translatedRoot Elkies28.K28Q048.datum016.translatedRoot
    Elkies28.K28Q048.datum014.exponent Elkies28.K28Q048.datum015.exponent Elkies28.K28Q048.datum016.exponent
    Elkies28.K28Q048.datum014.root Elkies28.K28Q048.datum015.root Elkies28.K28Q048.datum016.root
    36631 36632 36633
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum014 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum014 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum015 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum015 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum016 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum016 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum016 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36633, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139763) =
      [(36631, 2), (36632, 2), (36633, 2)])

/-- Fully split scalar CSR row 139764, above 436547. -/
theorem row_139764 : ordinaryPi (FullData.A.row (139764 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 436547) := ⟨Elkies28.K28Q048.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139764 : Fin 149155) 436547
    Elkies28.K28Q048.datum024.translatedRoot Elkies28.K28Q048.datum025.translatedRoot Elkies28.K28Q048.datum026.translatedRoot
    Elkies28.K28Q048.datum024.exponent Elkies28.K28Q048.datum025.exponent Elkies28.K28Q048.datum026.exponent
    Elkies28.K28Q048.datum024.root Elkies28.K28Q048.datum025.root Elkies28.K28Q048.datum026.root
    36641 36642 36643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum024 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum024 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum025 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum025 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum026 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum026 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum026 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139764) =
      [(36641, 2), (36642, 2), (36643, 2)])

/-- Fully split scalar CSR row 139765, above 436549. -/
theorem row_139765 : ordinaryPi (FullData.A.row (139765 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 436549) := ⟨Elkies28.K28Q048.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139765 : Fin 149155) 436549
    Elkies28.K28Q048.datum027.translatedRoot Elkies28.K28Q048.datum028.translatedRoot Elkies28.K28Q048.datum029.translatedRoot
    Elkies28.K28Q048.datum027.exponent Elkies28.K28Q048.datum028.exponent Elkies28.K28Q048.datum029.exponent
    Elkies28.K28Q048.datum027.root Elkies28.K28Q048.datum028.root Elkies28.K28Q048.datum029.root
    36644 36645 36646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum027 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum027 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum027 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum028 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum028 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum028 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum029 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum029 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum029 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139765) =
      [(36644, 2), (36645, 2), (36646, 2)])

/-- Fully split scalar CSR row 139766, above 436651. -/
theorem row_139766 : ordinaryPi (FullData.A.row (139766 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 436651) := ⟨Elkies28.K28Q048.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139766 : Fin 149155) 436651
    Elkies28.K28Q048.datum034.translatedRoot Elkies28.K28Q048.datum035.translatedRoot Elkies28.K28Q048.datum036.translatedRoot
    Elkies28.K28Q048.datum034.exponent Elkies28.K28Q048.datum035.exponent Elkies28.K28Q048.datum036.exponent
    Elkies28.K28Q048.datum034.root Elkies28.K28Q048.datum035.root Elkies28.K28Q048.datum036.root
    36651 36652 36653
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum034 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum034 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum034 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum035 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum035 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum035 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum036 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum036 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum036 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36653, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139766) =
      [(36651, 2), (36652, 2), (36653, 2)])

/-- Fully split scalar CSR row 139767, above 436673. -/
theorem row_139767 : ordinaryPi (FullData.A.row (139767 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 436673) := ⟨Elkies28.K28Q048.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139767 : Fin 149155) 436673
    Elkies28.K28Q048.datum037.translatedRoot Elkies28.K28Q048.datum038.translatedRoot Elkies28.K28Q048.datum039.translatedRoot
    Elkies28.K28Q048.datum037.exponent Elkies28.K28Q048.datum038.exponent Elkies28.K28Q048.datum039.exponent
    Elkies28.K28Q048.datum037.root Elkies28.K28Q048.datum038.root Elkies28.K28Q048.datum039.root
    36654 36655 36656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum037 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum037 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum038 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum038 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum039 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum039 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139767) =
      [(36654, 2), (36655, 2), (36656, 2)])

/-- Fully split scalar CSR row 139768, above 436889. -/
theorem row_139768 : ordinaryPi (FullData.A.row (139768 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 436889) := ⟨Elkies28.K28Q048.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139768 : Fin 149155) 436889
    Elkies28.K28Q048.datum048.translatedRoot Elkies28.K28Q048.datum049.translatedRoot Elkies28.K28Q048.datum050.translatedRoot
    Elkies28.K28Q048.datum048.exponent Elkies28.K28Q048.datum049.exponent Elkies28.K28Q048.datum050.exponent
    Elkies28.K28Q048.datum048.root Elkies28.K28Q048.datum049.root Elkies28.K28Q048.datum050.root
    36665 36666 36667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum048 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum048 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum049 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum049 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum049 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum050 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum050 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum050 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139768) =
      [(36665, 2), (36666, 2), (36667, 2)])

/-- Fully split scalar CSR row 139769, above 436967. -/
theorem row_139769 : ordinaryPi (FullData.A.row (139769 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 436967) := ⟨Elkies28.K28Q048.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139769 : Fin 149155) 436967
    Elkies28.K28Q048.datum052.translatedRoot Elkies28.K28Q048.datum053.translatedRoot Elkies28.K28Q048.datum054.translatedRoot
    Elkies28.K28Q048.datum052.exponent Elkies28.K28Q048.datum053.exponent Elkies28.K28Q048.datum054.exponent
    Elkies28.K28Q048.datum052.root Elkies28.K28Q048.datum053.root Elkies28.K28Q048.datum054.root
    36669 36670 36671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum052 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum052 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum053 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum053 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum053 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum054 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum054 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139769) =
      [(36669, 2), (36670, 2), (36671, 2)])

/-- Fully split scalar CSR row 139770, above 437071. -/
theorem row_139770 : ordinaryPi (FullData.A.row (139770 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 437071) := ⟨Elkies28.K28Q048.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139770 : Fin 149155) 437071
    Elkies28.K28Q048.datum059.translatedRoot Elkies28.K28Q048.datum060.translatedRoot Elkies28.K28Q048.datum061.translatedRoot
    Elkies28.K28Q048.datum059.exponent Elkies28.K28Q048.datum060.exponent Elkies28.K28Q048.datum061.exponent
    Elkies28.K28Q048.datum059.root Elkies28.K28Q048.datum060.root Elkies28.K28Q048.datum061.root
    36676 36677 36678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum059 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum059 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum060 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum060 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum060 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum061 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum061 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139770) =
      [(36676, 2), (36677, 2), (36678, 2)])

/-- Fully split scalar CSR row 139771, above 437111. -/
theorem row_139771 : ordinaryPi (FullData.A.row (139771 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 437111) := ⟨Elkies28.K28Q048.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139771 : Fin 149155) 437111
    Elkies28.K28Q048.datum064.translatedRoot Elkies28.K28Q048.datum065.translatedRoot Elkies28.K28Q048.datum066.translatedRoot
    Elkies28.K28Q048.datum064.exponent Elkies28.K28Q048.datum065.exponent Elkies28.K28Q048.datum066.exponent
    Elkies28.K28Q048.datum064.root Elkies28.K28Q048.datum065.root Elkies28.K28Q048.datum066.root
    36681 36682 36683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum064 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum064 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum065 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum065 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum066 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum066 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139771) =
      [(36681, 2), (36682, 2), (36683, 2)])

/-- Fully split scalar CSR row 139772, above 437263. -/
theorem row_139772 : ordinaryPi (FullData.A.row (139772 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 437263) := ⟨Elkies28.K28Q048.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139772 : Fin 149155) 437263
    Elkies28.K28Q048.datum076.translatedRoot Elkies28.K28Q048.datum077.translatedRoot Elkies28.K28Q048.datum078.translatedRoot
    Elkies28.K28Q048.datum076.exponent Elkies28.K28Q048.datum077.exponent Elkies28.K28Q048.datum078.exponent
    Elkies28.K28Q048.datum076.root Elkies28.K28Q048.datum077.root Elkies28.K28Q048.datum078.root
    36693 36694 36695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum076 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum076 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum077 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum077 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum078 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum078 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139772) =
      [(36693, 2), (36694, 2), (36695, 2)])

/-- Fully split scalar CSR row 139773, above 437357. -/
theorem row_139773 : ordinaryPi (FullData.A.row (139773 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 437357) := ⟨Elkies28.K28Q048.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139773 : Fin 149155) 437357
    Elkies28.K28Q048.datum083.translatedRoot Elkies28.K28Q048.datum084.translatedRoot Elkies28.K28Q048.datum085.translatedRoot
    Elkies28.K28Q048.datum083.exponent Elkies28.K28Q048.datum084.exponent Elkies28.K28Q048.datum085.exponent
    Elkies28.K28Q048.datum083.root Elkies28.K28Q048.datum084.root Elkies28.K28Q048.datum085.root
    36700 36701 36702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum083 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum083 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum084 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum084 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum085 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum085 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139773) =
      [(36700, 2), (36701, 2), (36702, 2)])

/-- Fully split scalar CSR row 139774, above 437413. -/
theorem row_139774 : ordinaryPi (FullData.A.row (139774 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 437413) := ⟨Elkies28.K28Q048.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139774 : Fin 149155) 437413
    Elkies28.K28Q048.datum088.translatedRoot Elkies28.K28Q048.datum089.translatedRoot Elkies28.K28Q048.datum090.translatedRoot
    Elkies28.K28Q048.datum088.exponent Elkies28.K28Q048.datum089.exponent Elkies28.K28Q048.datum090.exponent
    Elkies28.K28Q048.datum088.root Elkies28.K28Q048.datum089.root Elkies28.K28Q048.datum090.root
    36705 36706 36707
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum088 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum088 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum088 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum089 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum089 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum090 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum090 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36707, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139774) =
      [(36705, 2), (36706, 2), (36707, 2)])

/-- Fully split scalar CSR row 139775, above 437629. -/
theorem row_139775 : ordinaryPi (FullData.A.row (139775 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 437629) := ⟨Elkies28.K28Q048.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139775 : Fin 149155) 437629
    Elkies28.K28Q048.datum100.translatedRoot Elkies28.K28Q048.datum101.translatedRoot Elkies28.K28Q048.datum102.translatedRoot
    Elkies28.K28Q048.datum100.exponent Elkies28.K28Q048.datum101.exponent Elkies28.K28Q048.datum102.exponent
    Elkies28.K28Q048.datum100.root Elkies28.K28Q048.datum101.root Elkies28.K28Q048.datum102.root
    36717 36718 36719
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum100 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum100 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum100 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum101 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum101 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum102 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum102 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum102 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36719, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139775) =
      [(36717, 2), (36718, 2), (36719, 2)])

/-- Fully split scalar CSR row 139776, above 437861. -/
theorem row_139776 : ordinaryPi (FullData.A.row (139776 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 437861) := ⟨Elkies28.K28Q048.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139776 : Fin 149155) 437861
    Elkies28.K28Q048.datum115.translatedRoot Elkies28.K28Q048.datum116.translatedRoot Elkies28.K28Q048.datum117.translatedRoot
    Elkies28.K28Q048.datum115.exponent Elkies28.K28Q048.datum116.exponent Elkies28.K28Q048.datum117.exponent
    Elkies28.K28Q048.datum115.root Elkies28.K28Q048.datum116.root Elkies28.K28Q048.datum117.root
    36732 36733 36734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum115 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum115 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum115 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum116 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum116 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum116 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum117 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum117 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum117 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139776) =
      [(36732, 2), (36733, 2), (36734, 2)])

/-- Fully split scalar CSR row 139777, above 437947. -/
theorem row_139777 : ordinaryPi (FullData.A.row (139777 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 437947) := ⟨Elkies28.K28Q048.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139777 : Fin 149155) 437947
    Elkies28.K28Q048.datum120.translatedRoot Elkies28.K28Q048.datum121.translatedRoot Elkies28.K28Q048.datum122.translatedRoot
    Elkies28.K28Q048.datum120.exponent Elkies28.K28Q048.datum121.exponent Elkies28.K28Q048.datum122.exponent
    Elkies28.K28Q048.datum120.root Elkies28.K28Q048.datum121.root Elkies28.K28Q048.datum122.root
    36737 36738 36739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum120 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum120 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum121 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum121 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum122 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum122 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139777) =
      [(36737, 2), (36738, 2), (36739, 2)])

/-- Fully split scalar CSR row 139778, above 437953. -/
theorem row_139778 : ordinaryPi (FullData.A.row (139778 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 437953) := ⟨Elkies28.K28Q048.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139778 : Fin 149155) 437953
    Elkies28.K28Q048.datum123.translatedRoot Elkies28.K28Q048.datum124.translatedRoot Elkies28.K28Q048.datum125.translatedRoot
    Elkies28.K28Q048.datum123.exponent Elkies28.K28Q048.datum124.exponent Elkies28.K28Q048.datum125.exponent
    Elkies28.K28Q048.datum123.root Elkies28.K28Q048.datum124.root Elkies28.K28Q048.datum125.root
    36740 36741 36742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum123 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum123 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum124 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum124 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum125 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum125 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139778) =
      [(36740, 2), (36741, 2), (36742, 2)])

/-- Fully split scalar CSR row 139779, above 437977. -/
theorem row_139779 : ordinaryPi (FullData.A.row (139779 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 437977) := ⟨Elkies28.K28Q048.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139779 : Fin 149155) 437977
    Elkies28.K28Q048.datum127.translatedRoot Elkies28.K28Q048.datum128.translatedRoot Elkies28.K28Q048.datum129.translatedRoot
    Elkies28.K28Q048.datum127.exponent Elkies28.K28Q048.datum128.exponent Elkies28.K28Q048.datum129.exponent
    Elkies28.K28Q048.datum127.root Elkies28.K28Q048.datum128.root Elkies28.K28Q048.datum129.root
    36744 36745 36746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum127 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum127 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum128 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum128 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum129 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum129 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139779) =
      [(36744, 2), (36745, 2), (36746, 2)])

/-- Fully split scalar CSR row 139780, above 438169. -/
theorem row_139780 : ordinaryPi (FullData.A.row (139780 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 438169) := ⟨Elkies28.K28Q048.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139780 : Fin 149155) 438169
    Elkies28.K28Q048.datum135.translatedRoot Elkies28.K28Q048.datum136.translatedRoot Elkies28.K28Q048.datum137.translatedRoot
    Elkies28.K28Q048.datum135.exponent Elkies28.K28Q048.datum136.exponent Elkies28.K28Q048.datum137.exponent
    Elkies28.K28Q048.datum135.root Elkies28.K28Q048.datum136.root Elkies28.K28Q048.datum137.root
    36752 36753 36754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum135 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum135 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum135 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum136 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum136 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum137 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum137 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139780) =
      [(36752, 2), (36753, 2), (36754, 2)])

/-- Fully split scalar CSR row 139781, above 438259. -/
theorem row_139781 : ordinaryPi (FullData.A.row (139781 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 438259) := ⟨Elkies28.K28Q048.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139781 : Fin 149155) 438259
    Elkies28.K28Q048.datum140.translatedRoot Elkies28.K28Q048.datum141.translatedRoot Elkies28.K28Q048.datum142.translatedRoot
    Elkies28.K28Q048.datum140.exponent Elkies28.K28Q048.datum141.exponent Elkies28.K28Q048.datum142.exponent
    Elkies28.K28Q048.datum140.root Elkies28.K28Q048.datum141.root Elkies28.K28Q048.datum142.root
    36757 36758 36759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum140 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum140 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum141 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum141 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum142 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum142 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139781) =
      [(36757, 2), (36758, 2), (36759, 2)])

/-- Fully split scalar CSR row 139782, above 438401. -/
theorem row_139782 : ordinaryPi (FullData.A.row (139782 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 438401) := ⟨Elkies28.K28Q048.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139782 : Fin 149155) 438401
    Elkies28.K28Q048.datum149.translatedRoot Elkies28.K28Q048.datum150.translatedRoot Elkies28.K28Q048.datum151.translatedRoot
    Elkies28.K28Q048.datum149.exponent Elkies28.K28Q048.datum150.exponent Elkies28.K28Q048.datum151.exponent
    Elkies28.K28Q048.datum149.root Elkies28.K28Q048.datum150.root Elkies28.K28Q048.datum151.root
    36766 36767 36768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum149 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum149 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum150 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum150 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum151 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum151 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum151 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139782) =
      [(36766, 2), (36767, 2), (36768, 2)])

/-- Fully split scalar CSR row 139783, above 438551. -/
theorem row_139783 : ordinaryPi (FullData.A.row (139783 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 438551) := ⟨Elkies28.K28Q048.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139783 : Fin 149155) 438551
    Elkies28.K28Q048.datum157.translatedRoot Elkies28.K28Q048.datum158.translatedRoot Elkies28.K28Q048.datum159.translatedRoot
    Elkies28.K28Q048.datum157.exponent Elkies28.K28Q048.datum158.exponent Elkies28.K28Q048.datum159.exponent
    Elkies28.K28Q048.datum157.root Elkies28.K28Q048.datum158.root Elkies28.K28Q048.datum159.root
    36774 36775 36776
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum157 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum157 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum157 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum158 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum158 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum158 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum159 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum159 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36776, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139783) =
      [(36774, 2), (36775, 2), (36776, 2)])

/-- Fully split scalar CSR row 139784, above 438667. -/
theorem row_139784 : ordinaryPi (FullData.A.row (139784 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 438667) := ⟨Elkies28.K28Q048.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139784 : Fin 149155) 438667
    Elkies28.K28Q048.datum165.translatedRoot Elkies28.K28Q048.datum166.translatedRoot Elkies28.K28Q048.datum167.translatedRoot
    Elkies28.K28Q048.datum165.exponent Elkies28.K28Q048.datum166.exponent Elkies28.K28Q048.datum167.exponent
    Elkies28.K28Q048.datum165.root Elkies28.K28Q048.datum166.root Elkies28.K28Q048.datum167.root
    36782 36783 36784
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum165 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum165 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum166 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum166 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum166 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum167 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum167 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum167 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36784, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139784) =
      [(36782, 2), (36783, 2), (36784, 2)])

/-- Fully split scalar CSR row 139785, above 438769. -/
theorem row_139785 : ordinaryPi (FullData.A.row (139785 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 438769) := ⟨Elkies28.K28Q048.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139785 : Fin 149155) 438769
    Elkies28.K28Q048.datum172.translatedRoot Elkies28.K28Q048.datum173.translatedRoot Elkies28.K28Q048.datum174.translatedRoot
    Elkies28.K28Q048.datum172.exponent Elkies28.K28Q048.datum173.exponent Elkies28.K28Q048.datum174.exponent
    Elkies28.K28Q048.datum172.root Elkies28.K28Q048.datum173.root Elkies28.K28Q048.datum174.root
    36789 36790 36791
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum172 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum172 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum172 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum173 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum173 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum174 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum174 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36791, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139785) =
      [(36789, 2), (36790, 2), (36791, 2)])

/-- Fully split scalar CSR row 139786, above 438793. -/
theorem row_139786 : ordinaryPi (FullData.A.row (139786 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 438793) := ⟨Elkies28.K28Q048.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139786 : Fin 149155) 438793
    Elkies28.K28Q048.datum175.translatedRoot Elkies28.K28Q048.datum176.translatedRoot Elkies28.K28Q048.datum177.translatedRoot
    Elkies28.K28Q048.datum175.exponent Elkies28.K28Q048.datum176.exponent Elkies28.K28Q048.datum177.exponent
    Elkies28.K28Q048.datum175.root Elkies28.K28Q048.datum176.root Elkies28.K28Q048.datum177.root
    36792 36793 36794
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum175 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum175 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum176 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum176 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum177 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum177 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum177 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36794, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139786) =
      [(36792, 2), (36793, 2), (36794, 2)])

/-- Fully split scalar CSR row 139787, above 438913. -/
theorem row_139787 : ordinaryPi (FullData.A.row (139787 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 438913) := ⟨Elkies28.K28Q048.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139787 : Fin 149155) 438913
    Elkies28.K28Q048.datum182.translatedRoot Elkies28.K28Q048.datum183.translatedRoot Elkies28.K28Q048.datum184.translatedRoot
    Elkies28.K28Q048.datum182.exponent Elkies28.K28Q048.datum183.exponent Elkies28.K28Q048.datum184.exponent
    Elkies28.K28Q048.datum182.root Elkies28.K28Q048.datum183.root Elkies28.K28Q048.datum184.root
    36799 36800 36801
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum182 ∈ Elkies28.K28C183.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum182 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum183 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum183 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum184 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum184 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum184 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36801, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139787) =
      [(36799, 2), (36800, 2), (36801, 2)])

/-- Fully split scalar CSR row 139788, above 439253. -/
theorem row_139788 : ordinaryPi (FullData.A.row (139788 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439253) := ⟨Elkies28.K28Q048.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139788 : Fin 149155) 439253
    Elkies28.K28Q048.datum199.translatedRoot Elkies28.K28Q048.datum200.translatedRoot Elkies28.K28Q048.datum201.translatedRoot
    Elkies28.K28Q048.datum199.exponent Elkies28.K28Q048.datum200.exponent Elkies28.K28Q048.datum201.exponent
    Elkies28.K28Q048.datum199.root Elkies28.K28Q048.datum200.root Elkies28.K28Q048.datum201.root
    36816 36817 36818
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum199 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum199 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum200 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum200 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum201 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum201 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36818, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139788) =
      [(36816, 2), (36817, 2), (36818, 2)])

/-- Fully split scalar CSR row 139789, above 439289. -/
theorem row_139789 : ordinaryPi (FullData.A.row (139789 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439289) := ⟨Elkies28.K28Q048.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139789 : Fin 149155) 439289
    Elkies28.K28Q048.datum202.translatedRoot Elkies28.K28Q048.datum203.translatedRoot Elkies28.K28Q048.datum204.translatedRoot
    Elkies28.K28Q048.datum202.exponent Elkies28.K28Q048.datum203.exponent Elkies28.K28Q048.datum204.exponent
    Elkies28.K28Q048.datum202.root Elkies28.K28Q048.datum203.root Elkies28.K28Q048.datum204.root
    36819 36820 36821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum202 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum202 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum203 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum203 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum203 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum204 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum204 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum204 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139789) =
      [(36819, 2), (36820, 2), (36821, 2)])

/-- Fully split scalar CSR row 139790, above 439349. -/
theorem row_139790 : ordinaryPi (FullData.A.row (139790 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439349) := ⟨Elkies28.K28Q048.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139790 : Fin 149155) 439349
    Elkies28.K28Q048.datum206.translatedRoot Elkies28.K28Q048.datum207.translatedRoot Elkies28.K28Q048.datum208.translatedRoot
    Elkies28.K28Q048.datum206.exponent Elkies28.K28Q048.datum207.exponent Elkies28.K28Q048.datum208.exponent
    Elkies28.K28Q048.datum206.root Elkies28.K28Q048.datum207.root Elkies28.K28Q048.datum208.root
    36823 36824 36825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum206 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum206 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum207 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum207 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum208 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum208 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum208 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139790) =
      [(36823, 2), (36824, 2), (36825, 2)])

/-- Fully split scalar CSR row 139791, above 439429. -/
theorem row_139791 : ordinaryPi (FullData.A.row (139791 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439429) := ⟨Elkies28.K28Q048.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139791 : Fin 149155) 439429
    Elkies28.K28Q048.datum213.translatedRoot Elkies28.K28Q048.datum214.translatedRoot Elkies28.K28Q048.datum215.translatedRoot
    Elkies28.K28Q048.datum213.exponent Elkies28.K28Q048.datum214.exponent Elkies28.K28Q048.datum215.exponent
    Elkies28.K28Q048.datum213.root Elkies28.K28Q048.datum214.root Elkies28.K28Q048.datum215.root
    36830 36831 36832
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum213 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum213 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum214 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum214 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum215 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum215 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36832, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139791) =
      [(36830, 2), (36831, 2), (36832, 2)])

/-- Fully split scalar CSR row 139792, above 439459. -/
theorem row_139792 : ordinaryPi (FullData.A.row (139792 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439459) := ⟨Elkies28.K28Q048.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139792 : Fin 149155) 439459
    Elkies28.K28Q048.datum217.translatedRoot Elkies28.K28Q048.datum218.translatedRoot Elkies28.K28Q048.datum219.translatedRoot
    Elkies28.K28Q048.datum217.exponent Elkies28.K28Q048.datum218.exponent Elkies28.K28Q048.datum219.exponent
    Elkies28.K28Q048.datum217.root Elkies28.K28Q048.datum218.root Elkies28.K28Q048.datum219.root
    36834 36835 36836
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum217 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum217 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum218 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum218 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum219 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum219 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum219 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36836, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139792) =
      [(36834, 2), (36835, 2), (36836, 2)])

/-- Fully split scalar CSR row 139793, above 439471. -/
theorem row_139793 : ordinaryPi (FullData.A.row (139793 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439471) := ⟨Elkies28.K28Q048.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139793 : Fin 149155) 439471
    Elkies28.K28Q048.datum221.translatedRoot Elkies28.K28Q048.datum222.translatedRoot Elkies28.K28Q048.datum223.translatedRoot
    Elkies28.K28Q048.datum221.exponent Elkies28.K28Q048.datum222.exponent Elkies28.K28Q048.datum223.exponent
    Elkies28.K28Q048.datum221.root Elkies28.K28Q048.datum222.root Elkies28.K28Q048.datum223.root
    36838 36839 36840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum221 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum221 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum222 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum222 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum223 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum223 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139793) =
      [(36838, 2), (36839, 2), (36840, 2)])

/-- Fully split scalar CSR row 139794, above 439559. -/
theorem row_139794 : ordinaryPi (FullData.A.row (139794 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439559) := ⟨Elkies28.K28Q048.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139794 : Fin 149155) 439559
    Elkies28.K28Q048.datum226.translatedRoot Elkies28.K28Q048.datum227.translatedRoot Elkies28.K28Q048.datum228.translatedRoot
    Elkies28.K28Q048.datum226.exponent Elkies28.K28Q048.datum227.exponent Elkies28.K28Q048.datum228.exponent
    Elkies28.K28Q048.datum226.root Elkies28.K28Q048.datum227.root Elkies28.K28Q048.datum228.root
    36843 36844 36845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum226 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum226 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum226 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum227 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum227 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum227 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum228 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum228 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139794) =
      [(36843, 2), (36844, 2), (36845, 2)])

/-- Fully split scalar CSR row 139795, above 439631. -/
theorem row_139795 : ordinaryPi (FullData.A.row (139795 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439631) := ⟨Elkies28.K28Q048.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139795 : Fin 149155) 439631
    Elkies28.K28Q048.datum233.translatedRoot Elkies28.K28Q048.datum234.translatedRoot Elkies28.K28Q048.datum235.translatedRoot
    Elkies28.K28Q048.datum233.exponent Elkies28.K28Q048.datum234.exponent Elkies28.K28Q048.datum235.exponent
    Elkies28.K28Q048.datum233.root Elkies28.K28Q048.datum234.root Elkies28.K28Q048.datum235.root
    36850 36851 36852
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum233 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum233 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum233 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum234 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum234 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum235 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum235 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36852, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139795) =
      [(36850, 2), (36851, 2), (36852, 2)])

/-- Fully split scalar CSR row 139796, above 439639. -/
theorem row_139796 : ordinaryPi (FullData.A.row (139796 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439639) := ⟨Elkies28.K28Q048.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139796 : Fin 149155) 439639
    Elkies28.K28Q048.datum236.translatedRoot Elkies28.K28Q048.datum237.translatedRoot Elkies28.K28Q048.datum238.translatedRoot
    Elkies28.K28Q048.datum236.exponent Elkies28.K28Q048.datum237.exponent Elkies28.K28Q048.datum238.exponent
    Elkies28.K28Q048.datum236.root Elkies28.K28Q048.datum237.root Elkies28.K28Q048.datum238.root
    36853 36854 36855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum236 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum236 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum237 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum237 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum237 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum238 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum238 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum238 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139796) =
      [(36853, 2), (36854, 2), (36855, 2)])

/-- Fully split scalar CSR row 139797, above 439687. -/
theorem row_139797 : ordinaryPi (FullData.A.row (139797 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439687) := ⟨Elkies28.K28Q048.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139797 : Fin 149155) 439687
    Elkies28.K28Q048.datum240.translatedRoot Elkies28.K28Q048.datum241.translatedRoot Elkies28.K28Q048.datum242.translatedRoot
    Elkies28.K28Q048.datum240.exponent Elkies28.K28Q048.datum241.exponent Elkies28.K28Q048.datum242.exponent
    Elkies28.K28Q048.datum240.root Elkies28.K28Q048.datum241.root Elkies28.K28Q048.datum242.root
    36857 36858 36859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum240 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum240 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum240 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum241 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum241 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum241 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum242 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum242 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139797) =
      [(36857, 2), (36858, 2), (36859, 2)])

/-- Fully split scalar CSR row 139798, above 439763. -/
theorem row_139798 : ordinaryPi (FullData.A.row (139798 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439763) := ⟨Elkies28.K28Q048.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139798 : Fin 149155) 439763
    Elkies28.K28Q048.datum248.translatedRoot Elkies28.K28Q048.datum249.translatedRoot Elkies28.K28Q048.datum250.translatedRoot
    Elkies28.K28Q048.datum248.exponent Elkies28.K28Q048.datum249.exponent Elkies28.K28Q048.datum250.exponent
    Elkies28.K28Q048.datum248.root Elkies28.K28Q048.datum249.root Elkies28.K28Q048.datum250.root
    36865 36866 36867
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum248 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum248 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum248 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum249 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum249 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum249 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum250 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum250 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36867, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139798) =
      [(36865, 2), (36866, 2), (36867, 2)])

/-- Fully split scalar CSR row 139799, above 439771. -/
theorem row_139799 : ordinaryPi (FullData.A.row (139799 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439771) := ⟨Elkies28.K28Q048.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139799 : Fin 149155) 439771
    Elkies28.K28Q048.datum251.translatedRoot Elkies28.K28Q048.datum252.translatedRoot Elkies28.K28Q048.datum253.translatedRoot
    Elkies28.K28Q048.datum251.exponent Elkies28.K28Q048.datum252.exponent Elkies28.K28Q048.datum253.exponent
    Elkies28.K28Q048.datum251.root Elkies28.K28Q048.datum252.root Elkies28.K28Q048.datum253.root
    36868 36869 36870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum251 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum251 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum252 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum252 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum253 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum253 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139799) =
      [(36868, 2), (36869, 2), (36870, 2)])

/-- Fully split scalar CSR row 139800, above 439853. -/
theorem row_139800 : ordinaryPi (FullData.A.row (139800 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439853) := ⟨Elkies28.K28Q048.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139800 : Fin 149155) 439853
    Elkies28.K28Q048.datum256.translatedRoot Elkies28.K28Q048.datum257.translatedRoot Elkies28.K28Q048.datum258.translatedRoot
    Elkies28.K28Q048.datum256.exponent Elkies28.K28Q048.datum257.exponent Elkies28.K28Q048.datum258.exponent
    Elkies28.K28Q048.datum256.root Elkies28.K28Q048.datum257.root Elkies28.K28Q048.datum258.root
    36873 36874 36875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum256 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum256 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum257 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum257 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum258 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum258 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139800) =
      [(36873, 2), (36874, 2), (36875, 2)])

/-- Fully split scalar CSR row 139801, above 439949. -/
theorem row_139801 : ordinaryPi (FullData.A.row (139801 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439949) := ⟨Elkies28.K28Q048.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139801 : Fin 149155) 439949
    Elkies28.K28Q048.datum261.translatedRoot Elkies28.K28Q048.datum262.translatedRoot Elkies28.K28Q048.datum263.translatedRoot
    Elkies28.K28Q048.datum261.exponent Elkies28.K28Q048.datum262.exponent Elkies28.K28Q048.datum263.exponent
    Elkies28.K28Q048.datum261.root Elkies28.K28Q048.datum262.root Elkies28.K28Q048.datum263.root
    36878 36879 36880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum261 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum261 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum261 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum262 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum262 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum262 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum263 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum263 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum263 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139801) =
      [(36878, 2), (36879, 2), (36880, 2)])

/-- Fully split scalar CSR row 139802, above 439973. -/
theorem row_139802 : ordinaryPi (FullData.A.row (139802 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439973) := ⟨Elkies28.K28Q048.datum265.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139802 : Fin 149155) 439973
    Elkies28.K28Q048.datum265.translatedRoot Elkies28.K28Q048.datum266.translatedRoot Elkies28.K28Q048.datum267.translatedRoot
    Elkies28.K28Q048.datum265.exponent Elkies28.K28Q048.datum266.exponent Elkies28.K28Q048.datum267.exponent
    Elkies28.K28Q048.datum265.root Elkies28.K28Q048.datum266.root Elkies28.K28Q048.datum267.root
    36882 36883 36884
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum265 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum265 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum266 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum266 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum267 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum267 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36884, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139802) =
      [(36882, 2), (36883, 2), (36884, 2)])

/-- Fully split scalar CSR row 139803, above 439981. -/
theorem row_139803 : ordinaryPi (FullData.A.row (139803 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 439981) := ⟨Elkies28.K28Q048.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139803 : Fin 149155) 439981
    Elkies28.K28Q048.datum268.translatedRoot Elkies28.K28Q048.datum269.translatedRoot Elkies28.K28Q048.datum270.translatedRoot
    Elkies28.K28Q048.datum268.exponent Elkies28.K28Q048.datum269.exponent Elkies28.K28Q048.datum270.exponent
    Elkies28.K28Q048.datum268.root Elkies28.K28Q048.datum269.root Elkies28.K28Q048.datum270.root
    36885 36886 36887
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum268 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum268 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum269 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum269 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum270 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum270 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum270 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36887, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139803) =
      [(36885, 2), (36886, 2), (36887, 2)])

/-- Fully split scalar CSR row 139804, above 440023. -/
theorem row_139804 : ordinaryPi (FullData.A.row (139804 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 440023) := ⟨Elkies28.K28Q048.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139804 : Fin 149155) 440023
    Elkies28.K28Q048.datum272.translatedRoot Elkies28.K28Q048.datum273.translatedRoot Elkies28.K28Q048.datum274.translatedRoot
    Elkies28.K28Q048.datum272.exponent Elkies28.K28Q048.datum273.exponent Elkies28.K28Q048.datum274.exponent
    Elkies28.K28Q048.datum272.root Elkies28.K28Q048.datum273.root Elkies28.K28Q048.datum274.root
    36889 36890 36891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum272 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum272 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum273 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum273 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum274 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum274 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139804) =
      [(36889, 2), (36890, 2), (36891, 2)])

/-- Fully split scalar CSR row 139805, above 440159. -/
theorem row_139805 : ordinaryPi (FullData.A.row (139805 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 440159) := ⟨Elkies28.K28Q048.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139805 : Fin 149155) 440159
    Elkies28.K28Q048.datum276.translatedRoot Elkies28.K28Q048.datum277.translatedRoot Elkies28.K28Q048.datum278.translatedRoot
    Elkies28.K28Q048.datum276.exponent Elkies28.K28Q048.datum277.exponent Elkies28.K28Q048.datum278.exponent
    Elkies28.K28Q048.datum276.root Elkies28.K28Q048.datum277.root Elkies28.K28Q048.datum278.root
    36893 36894 36895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum276 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum276 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum276 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum277 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum277 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum278 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum278 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139805) =
      [(36893, 2), (36894, 2), (36895, 2)])

/-- Fully split scalar CSR row 139806, above 440227. -/
theorem row_139806 : ordinaryPi (FullData.A.row (139806 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 440227) := ⟨Elkies28.K28Q048.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139806 : Fin 149155) 440227
    Elkies28.K28Q048.datum282.translatedRoot Elkies28.K28Q048.datum283.translatedRoot Elkies28.K28Q048.datum284.translatedRoot
    Elkies28.K28Q048.datum282.exponent Elkies28.K28Q048.datum283.exponent Elkies28.K28Q048.datum284.exponent
    Elkies28.K28Q048.datum282.root Elkies28.K28Q048.datum283.root Elkies28.K28Q048.datum284.root
    36899 36900 36901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum282 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum282 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum282 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum283 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum283 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum283 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum284 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum284 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139806) =
      [(36899, 2), (36900, 2), (36901, 2)])

/-- Fully split scalar CSR row 139807, above 440389. -/
theorem row_139807 : ordinaryPi (FullData.A.row (139807 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 440389) := ⟨Elkies28.K28Q048.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139807 : Fin 149155) 440389
    Elkies28.K28Q048.datum291.translatedRoot Elkies28.K28Q048.datum292.translatedRoot Elkies28.K28Q048.datum293.translatedRoot
    Elkies28.K28Q048.datum291.exponent Elkies28.K28Q048.datum292.exponent Elkies28.K28Q048.datum293.exponent
    Elkies28.K28Q048.datum291.root Elkies28.K28Q048.datum292.root Elkies28.K28Q048.datum293.root
    36908 36909 36910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum291 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum291 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum292 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum292 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum293 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum293 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139807) =
      [(36908, 2), (36909, 2), (36910, 2)])

/-- Fully split scalar CSR row 139808, above 440507. -/
theorem row_139808 : ordinaryPi (FullData.A.row (139808 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 440507) := ⟨Elkies28.K28Q048.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139808 : Fin 149155) 440507
    Elkies28.K28Q048.datum298.translatedRoot Elkies28.K28Q048.datum299.translatedRoot Elkies28.K28Q048.datum300.translatedRoot
    Elkies28.K28Q048.datum298.exponent Elkies28.K28Q048.datum299.exponent Elkies28.K28Q048.datum300.exponent
    Elkies28.K28Q048.datum298.root Elkies28.K28Q048.datum299.root Elkies28.K28Q048.datum300.root
    36915 36916 36917
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum298 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum298 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum298 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum299 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum299 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum299 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum300 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum300 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum300 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36917, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139808) =
      [(36915, 2), (36916, 2), (36917, 2)])

/-- Fully split scalar CSR row 139809, above 440651. -/
theorem row_139809 : ordinaryPi (FullData.A.row (139809 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 440651) := ⟨Elkies28.K28Q048.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139809 : Fin 149155) 440651
    Elkies28.K28Q048.datum306.translatedRoot Elkies28.K28Q048.datum307.translatedRoot Elkies28.K28Q048.datum308.translatedRoot
    Elkies28.K28Q048.datum306.exponent Elkies28.K28Q048.datum307.exponent Elkies28.K28Q048.datum308.exponent
    Elkies28.K28Q048.datum306.root Elkies28.K28Q048.datum307.root Elkies28.K28Q048.datum308.root
    36923 36924 36925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum306 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum306 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum307 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum307 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum307 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum308 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum308 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139809) =
      [(36923, 2), (36924, 2), (36925, 2)])

/-- Fully split scalar CSR row 139810, above 440681. -/
theorem row_139810 : ordinaryPi (FullData.A.row (139810 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 440681) := ⟨Elkies28.K28Q048.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139810 : Fin 149155) 440681
    Elkies28.K28Q048.datum311.translatedRoot Elkies28.K28Q048.datum312.translatedRoot Elkies28.K28Q048.datum313.translatedRoot
    Elkies28.K28Q048.datum311.exponent Elkies28.K28Q048.datum312.exponent Elkies28.K28Q048.datum313.exponent
    Elkies28.K28Q048.datum311.root Elkies28.K28Q048.datum312.root Elkies28.K28Q048.datum313.root
    36928 36929 36930
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum311 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum311 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum311 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum312 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum312 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum312 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum313 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum313 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum313 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36930, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139810) =
      [(36928, 2), (36929, 2), (36930, 2)])

/-- Fully split scalar CSR row 139811, above 440939. -/
theorem row_139811 : ordinaryPi (FullData.A.row (139811 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 440939) := ⟨Elkies28.K28Q048.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139811 : Fin 149155) 440939
    Elkies28.K28Q048.datum321.translatedRoot Elkies28.K28Q048.datum322.translatedRoot Elkies28.K28Q048.datum323.translatedRoot
    Elkies28.K28Q048.datum321.exponent Elkies28.K28Q048.datum322.exponent Elkies28.K28Q048.datum323.exponent
    Elkies28.K28Q048.datum321.root Elkies28.K28Q048.datum322.root Elkies28.K28Q048.datum323.root
    36938 36939 36940
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum321 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum321 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum321 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum322 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum322 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum323 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum323 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36940, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139811) =
      [(36938, 2), (36939, 2), (36940, 2)])

/-- Fully split scalar CSR row 139812, above 440941. -/
theorem row_139812 : ordinaryPi (FullData.A.row (139812 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 440941) := ⟨Elkies28.K28Q048.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139812 : Fin 149155) 440941
    Elkies28.K28Q048.datum324.translatedRoot Elkies28.K28Q048.datum325.translatedRoot Elkies28.K28Q048.datum326.translatedRoot
    Elkies28.K28Q048.datum324.exponent Elkies28.K28Q048.datum325.exponent Elkies28.K28Q048.datum326.exponent
    Elkies28.K28Q048.datum324.root Elkies28.K28Q048.datum325.root Elkies28.K28Q048.datum326.root
    36941 36942 36943
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum324 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum324 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum325 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum325 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum326 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum326 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum326 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36943, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139812) =
      [(36941, 2), (36942, 2), (36943, 2)])

/-- Fully split scalar CSR row 139813, above 440953. -/
theorem row_139813 : ordinaryPi (FullData.A.row (139813 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 440953) := ⟨Elkies28.K28Q048.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139813 : Fin 149155) 440953
    Elkies28.K28Q048.datum327.translatedRoot Elkies28.K28Q048.datum328.translatedRoot Elkies28.K28Q048.datum329.translatedRoot
    Elkies28.K28Q048.datum327.exponent Elkies28.K28Q048.datum328.exponent Elkies28.K28Q048.datum329.exponent
    Elkies28.K28Q048.datum327.root Elkies28.K28Q048.datum328.root Elkies28.K28Q048.datum329.root
    36944 36945 36946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum327 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum327 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum327 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum328 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum328 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum329 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum329 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139813) =
      [(36944, 2), (36945, 2), (36946, 2)])

/-- Fully split scalar CSR row 139814, above 440989. -/
theorem row_139814 : ordinaryPi (FullData.A.row (139814 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 440989) := ⟨Elkies28.K28Q048.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139814 : Fin 149155) 440989
    Elkies28.K28Q048.datum332.translatedRoot Elkies28.K28Q048.datum333.translatedRoot Elkies28.K28Q048.datum334.translatedRoot
    Elkies28.K28Q048.datum332.exponent Elkies28.K28Q048.datum333.exponent Elkies28.K28Q048.datum334.exponent
    Elkies28.K28Q048.datum332.root Elkies28.K28Q048.datum333.root Elkies28.K28Q048.datum334.root
    36949 36950 36951
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum332 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum332 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum333 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum333 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum334 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum334 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36951, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139814) =
      [(36949, 2), (36950, 2), (36951, 2)])

/-- Fully split scalar CSR row 139815, above 441053. -/
theorem row_139815 : ordinaryPi (FullData.A.row (139815 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 441053) := ⟨Elkies28.K28Q048.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139815 : Fin 149155) 441053
    Elkies28.K28Q048.datum338.translatedRoot Elkies28.K28Q048.datum339.translatedRoot Elkies28.K28Q048.datum340.translatedRoot
    Elkies28.K28Q048.datum338.exponent Elkies28.K28Q048.datum339.exponent Elkies28.K28Q048.datum340.exponent
    Elkies28.K28Q048.datum338.root Elkies28.K28Q048.datum339.root Elkies28.K28Q048.datum340.root
    36955 36956 36957
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum338 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum338 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum338 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum339 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum339 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum339 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum340 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum340 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36957, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139815) =
      [(36955, 2), (36956, 2), (36957, 2)])

/-- Fully split scalar CSR row 139816, above 441101. -/
theorem row_139816 : ordinaryPi (FullData.A.row (139816 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 441101) := ⟨Elkies28.K28Q048.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139816 : Fin 149155) 441101
    Elkies28.K28Q048.datum342.translatedRoot Elkies28.K28Q048.datum343.translatedRoot Elkies28.K28Q048.datum344.translatedRoot
    Elkies28.K28Q048.datum342.exponent Elkies28.K28Q048.datum343.exponent Elkies28.K28Q048.datum344.exponent
    Elkies28.K28Q048.datum342.root Elkies28.K28Q048.datum343.root Elkies28.K28Q048.datum344.root
    36959 36960 36961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum342 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum342 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum343 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum343 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum344 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum344 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139816) =
      [(36959, 2), (36960, 2), (36961, 2)])

/-- Fully split scalar CSR row 139817, above 441121. -/
theorem row_139817 : ordinaryPi (FullData.A.row (139817 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 441121) := ⟨Elkies28.K28Q048.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139817 : Fin 149155) 441121
    Elkies28.K28Q048.datum346.translatedRoot Elkies28.K28Q048.datum347.translatedRoot Elkies28.K28Q048.datum348.translatedRoot
    Elkies28.K28Q048.datum346.exponent Elkies28.K28Q048.datum347.exponent Elkies28.K28Q048.datum348.exponent
    Elkies28.K28Q048.datum346.root Elkies28.K28Q048.datum347.root Elkies28.K28Q048.datum348.root
    36963 36964 36965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum346 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum346 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum347 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum347 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum348 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum348 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139817) =
      [(36963, 2), (36964, 2), (36965, 2)])

/-- Fully split scalar CSR row 139818, above 441179. -/
theorem row_139818 : ordinaryPi (FullData.A.row (139818 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 441179) := ⟨Elkies28.K28Q048.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139818 : Fin 149155) 441179
    Elkies28.K28Q048.datum350.translatedRoot Elkies28.K28Q048.datum351.translatedRoot Elkies28.K28Q048.datum352.translatedRoot
    Elkies28.K28Q048.datum350.exponent Elkies28.K28Q048.datum351.exponent Elkies28.K28Q048.datum352.exponent
    Elkies28.K28Q048.datum350.root Elkies28.K28Q048.datum351.root Elkies28.K28Q048.datum352.root
    36967 36968 36969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum350 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum350 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum351 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum351 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum351 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum352 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum352 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139818) =
      [(36967, 2), (36968, 2), (36969, 2)])

/-- Fully split scalar CSR row 139819, above 441361. -/
theorem row_139819 : ordinaryPi (FullData.A.row (139819 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 441361) := ⟨Elkies28.K28Q048.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139819 : Fin 149155) 441361
    Elkies28.K28Q048.datum359.translatedRoot Elkies28.K28Q048.datum360.translatedRoot Elkies28.K28Q048.datum361.translatedRoot
    Elkies28.K28Q048.datum359.exponent Elkies28.K28Q048.datum360.exponent Elkies28.K28Q048.datum361.exponent
    Elkies28.K28Q048.datum359.root Elkies28.K28Q048.datum360.root Elkies28.K28Q048.datum361.root
    36976 36977 36978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum359 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum359 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum360 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum360 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum361 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum361 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139819) =
      [(36976, 2), (36977, 2), (36978, 2)])

/-- Fully split scalar CSR row 139820, above 441647. -/
theorem row_139820 : ordinaryPi (FullData.A.row (139820 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 441647) := ⟨Elkies28.K28Q048.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139820 : Fin 149155) 441647
    Elkies28.K28Q048.datum376.translatedRoot Elkies28.K28Q048.datum377.translatedRoot Elkies28.K28Q048.datum378.translatedRoot
    Elkies28.K28Q048.datum376.exponent Elkies28.K28Q048.datum377.exponent Elkies28.K28Q048.datum378.exponent
    Elkies28.K28Q048.datum376.root Elkies28.K28Q048.datum377.root Elkies28.K28Q048.datum378.root
    36993 36994 36995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum376 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum376 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum377 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum377 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum377 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum378 ∈ Elkies28.K28C184.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum378 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨36995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139820) =
      [(36993, 2), (36994, 2), (36995, 2)])

/-- Fully split scalar CSR row 139821, above 441811. -/
theorem row_139821 : ordinaryPi (FullData.A.row (139821 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 441811) := ⟨Elkies28.K28Q048.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139821 : Fin 149155) 441811
    Elkies28.K28Q048.datum384.translatedRoot Elkies28.K28Q048.datum385.translatedRoot Elkies28.K28Q048.datum386.translatedRoot
    Elkies28.K28Q048.datum384.exponent Elkies28.K28Q048.datum385.exponent Elkies28.K28Q048.datum386.exponent
    Elkies28.K28Q048.datum384.root Elkies28.K28Q048.datum385.root Elkies28.K28Q048.datum386.root
    37001 37002 37003
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum384 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum384 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum384 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum385 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum385 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum386 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum386 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37003, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139821) =
      [(37001, 2), (37002, 2), (37003, 2)])

/-- Fully split scalar CSR row 139822, above 441841. -/
theorem row_139822 : ordinaryPi (FullData.A.row (139822 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 441841) := ⟨Elkies28.K28Q048.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139822 : Fin 149155) 441841
    Elkies28.K28Q048.datum388.translatedRoot Elkies28.K28Q048.datum389.translatedRoot Elkies28.K28Q048.datum390.translatedRoot
    Elkies28.K28Q048.datum388.exponent Elkies28.K28Q048.datum389.exponent Elkies28.K28Q048.datum390.exponent
    Elkies28.K28Q048.datum388.root Elkies28.K28Q048.datum389.root Elkies28.K28Q048.datum390.root
    37005 37006 37007
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum388 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum388 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum388 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum389 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum389 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum390 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum390 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37007, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139822) =
      [(37005, 2), (37006, 2), (37007, 2)])

/-- Fully split scalar CSR row 139823, above 441907. -/
theorem row_139823 : ordinaryPi (FullData.A.row (139823 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 441907) := ⟨Elkies28.K28Q048.datum392.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139823 : Fin 149155) 441907
    Elkies28.K28Q048.datum392.translatedRoot Elkies28.K28Q048.datum393.translatedRoot Elkies28.K28Q048.datum394.translatedRoot
    Elkies28.K28Q048.datum392.exponent Elkies28.K28Q048.datum393.exponent Elkies28.K28Q048.datum394.exponent
    Elkies28.K28Q048.datum392.root Elkies28.K28Q048.datum393.root Elkies28.K28Q048.datum394.root
    37009 37010 37011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum392 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum392 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum392 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum393 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum393 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum393 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum394 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum394 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum394 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139823) =
      [(37009, 2), (37010, 2), (37011, 2)])

/-- Fully split scalar CSR row 139824, above 441937. -/
theorem row_139824 : ordinaryPi (FullData.A.row (139824 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 441937) := ⟨Elkies28.K28Q048.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139824 : Fin 149155) 441937
    Elkies28.K28Q048.datum396.translatedRoot Elkies28.K28Q048.datum397.translatedRoot Elkies28.K28Q048.datum398.translatedRoot
    Elkies28.K28Q048.datum396.exponent Elkies28.K28Q048.datum397.exponent Elkies28.K28Q048.datum398.exponent
    Elkies28.K28Q048.datum396.root Elkies28.K28Q048.datum397.root Elkies28.K28Q048.datum398.root
    37013 37014 37015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum396 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum396 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum396 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum397 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum397 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum397 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum398 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum398 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q048.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139824) =
      [(37013, 2), (37014, 2), (37015, 2)])

/-- Fully split scalar CSR row 139825, above 442003. -/
theorem row_139825 : ordinaryPi (FullData.A.row (139825 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442003) := ⟨Elkies28.K28Q049.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139825 : Fin 149155) 442003
    Elkies28.K28Q049.datum001.translatedRoot Elkies28.K28Q049.datum002.translatedRoot Elkies28.K28Q049.datum003.translatedRoot
    Elkies28.K28Q049.datum001.exponent Elkies28.K28Q049.datum002.exponent Elkies28.K28Q049.datum003.exponent
    Elkies28.K28Q049.datum001.root Elkies28.K28Q049.datum002.root Elkies28.K28Q049.datum003.root
    37018 37019 37020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum001 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum001 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum001 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum002 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum002 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum002 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum003 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum003 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum003 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139825) =
      [(37018, 2), (37019, 2), (37020, 2)])

/-- Fully split scalar CSR row 139826, above 442007. -/
theorem row_139826 : ordinaryPi (FullData.A.row (139826 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442007) := ⟨Elkies28.K28Q049.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139826 : Fin 149155) 442007
    Elkies28.K28Q049.datum004.translatedRoot Elkies28.K28Q049.datum005.translatedRoot Elkies28.K28Q049.datum006.translatedRoot
    Elkies28.K28Q049.datum004.exponent Elkies28.K28Q049.datum005.exponent Elkies28.K28Q049.datum006.exponent
    Elkies28.K28Q049.datum004.root Elkies28.K28Q049.datum005.root Elkies28.K28Q049.datum006.root
    37021 37022 37023
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum004 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum004 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum004 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum005 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum005 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum005 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum006 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum006 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum006 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37023, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139826) =
      [(37021, 2), (37022, 2), (37023, 2)])

/-- Fully split scalar CSR row 139827, above 442033. -/
theorem row_139827 : ordinaryPi (FullData.A.row (139827 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442033) := ⟨Elkies28.K28Q049.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139827 : Fin 149155) 442033
    Elkies28.K28Q049.datum009.translatedRoot Elkies28.K28Q049.datum010.translatedRoot Elkies28.K28Q049.datum011.translatedRoot
    Elkies28.K28Q049.datum009.exponent Elkies28.K28Q049.datum010.exponent Elkies28.K28Q049.datum011.exponent
    Elkies28.K28Q049.datum009.root Elkies28.K28Q049.datum010.root Elkies28.K28Q049.datum011.root
    37026 37027 37028
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum009 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum009 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum010 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum010 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum010 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum011 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum011 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum011 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37028, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139827) =
      [(37026, 2), (37027, 2), (37028, 2)])

/-- Fully split scalar CSR row 139828, above 442109. -/
theorem row_139828 : ordinaryPi (FullData.A.row (139828 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442109) := ⟨Elkies28.K28Q049.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139828 : Fin 149155) 442109
    Elkies28.K28Q049.datum013.translatedRoot Elkies28.K28Q049.datum014.translatedRoot Elkies28.K28Q049.datum015.translatedRoot
    Elkies28.K28Q049.datum013.exponent Elkies28.K28Q049.datum014.exponent Elkies28.K28Q049.datum015.exponent
    Elkies28.K28Q049.datum013.root Elkies28.K28Q049.datum014.root Elkies28.K28Q049.datum015.root
    37030 37031 37032
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum013 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum013 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum014 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum014 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum015 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum015 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37032, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139828) =
      [(37030, 2), (37031, 2), (37032, 2)])

/-- Fully split scalar CSR row 139829, above 442121. -/
theorem row_139829 : ordinaryPi (FullData.A.row (139829 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442121) := ⟨Elkies28.K28Q049.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139829 : Fin 149155) 442121
    Elkies28.K28Q049.datum016.translatedRoot Elkies28.K28Q049.datum017.translatedRoot Elkies28.K28Q049.datum018.translatedRoot
    Elkies28.K28Q049.datum016.exponent Elkies28.K28Q049.datum017.exponent Elkies28.K28Q049.datum018.exponent
    Elkies28.K28Q049.datum016.root Elkies28.K28Q049.datum017.root Elkies28.K28Q049.datum018.root
    37033 37034 37035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum016 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum016 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum016 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum017 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum017 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum017 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum018 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum018 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum018 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139829) =
      [(37033, 2), (37034, 2), (37035, 2)])

/-- Fully split scalar CSR row 139830, above 442181. -/
theorem row_139830 : ordinaryPi (FullData.A.row (139830 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442181) := ⟨Elkies28.K28Q049.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139830 : Fin 149155) 442181
    Elkies28.K28Q049.datum023.translatedRoot Elkies28.K28Q049.datum024.translatedRoot Elkies28.K28Q049.datum025.translatedRoot
    Elkies28.K28Q049.datum023.exponent Elkies28.K28Q049.datum024.exponent Elkies28.K28Q049.datum025.exponent
    Elkies28.K28Q049.datum023.root Elkies28.K28Q049.datum024.root Elkies28.K28Q049.datum025.root
    37040 37041 37042
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum023 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum023 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum024 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum024 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum025 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum025 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37042, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139830) =
      [(37040, 2), (37041, 2), (37042, 2)])

/-- Fully split scalar CSR row 139831, above 442439. -/
theorem row_139831 : ordinaryPi (FullData.A.row (139831 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442439) := ⟨Elkies28.K28Q049.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139831 : Fin 149155) 442439
    Elkies28.K28Q049.datum037.translatedRoot Elkies28.K28Q049.datum038.translatedRoot Elkies28.K28Q049.datum039.translatedRoot
    Elkies28.K28Q049.datum037.exponent Elkies28.K28Q049.datum038.exponent Elkies28.K28Q049.datum039.exponent
    Elkies28.K28Q049.datum037.root Elkies28.K28Q049.datum038.root Elkies28.K28Q049.datum039.root
    37054 37055 37056
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum037 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum037 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum038 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum038 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum039 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum039 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37056, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139831) =
      [(37054, 2), (37055, 2), (37056, 2)])

/-- Fully split scalar CSR row 139832, above 442499. -/
theorem row_139832 : ordinaryPi (FullData.A.row (139832 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442499) := ⟨Elkies28.K28Q049.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139832 : Fin 149155) 442499
    Elkies28.K28Q049.datum043.translatedRoot Elkies28.K28Q049.datum044.translatedRoot Elkies28.K28Q049.datum045.translatedRoot
    Elkies28.K28Q049.datum043.exponent Elkies28.K28Q049.datum044.exponent Elkies28.K28Q049.datum045.exponent
    Elkies28.K28Q049.datum043.root Elkies28.K28Q049.datum044.root Elkies28.K28Q049.datum045.root
    37060 37061 37062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum043 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum043 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum044 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum044 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum044 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum045 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum045 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum045 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139832) =
      [(37060, 2), (37061, 2), (37062, 2)])

/-- Fully split scalar CSR row 139833, above 442601. -/
theorem row_139833 : ordinaryPi (FullData.A.row (139833 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442601) := ⟨Elkies28.K28Q049.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139833 : Fin 149155) 442601
    Elkies28.K28Q049.datum051.translatedRoot Elkies28.K28Q049.datum052.translatedRoot Elkies28.K28Q049.datum053.translatedRoot
    Elkies28.K28Q049.datum051.exponent Elkies28.K28Q049.datum052.exponent Elkies28.K28Q049.datum053.exponent
    Elkies28.K28Q049.datum051.root Elkies28.K28Q049.datum052.root Elkies28.K28Q049.datum053.root
    37068 37069 37070
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum051 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum051 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum051 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum052 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum052 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum053 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum053 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum053 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37070, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139833) =
      [(37068, 2), (37069, 2), (37070, 2)])

/-- Fully split scalar CSR row 139834, above 442609. -/
theorem row_139834 : ordinaryPi (FullData.A.row (139834 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442609) := ⟨Elkies28.K28Q049.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139834 : Fin 149155) 442609
    Elkies28.K28Q049.datum054.translatedRoot Elkies28.K28Q049.datum055.translatedRoot Elkies28.K28Q049.datum056.translatedRoot
    Elkies28.K28Q049.datum054.exponent Elkies28.K28Q049.datum055.exponent Elkies28.K28Q049.datum056.exponent
    Elkies28.K28Q049.datum054.root Elkies28.K28Q049.datum055.root Elkies28.K28Q049.datum056.root
    37071 37072 37073
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum054 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum054 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum055 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum055 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum056 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum056 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37073, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139834) =
      [(37071, 2), (37072, 2), (37073, 2)])

/-- Fully split scalar CSR row 139835, above 442633. -/
theorem row_139835 : ordinaryPi (FullData.A.row (139835 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442633) := ⟨Elkies28.K28Q049.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139835 : Fin 149155) 442633
    Elkies28.K28Q049.datum058.translatedRoot Elkies28.K28Q049.datum059.translatedRoot Elkies28.K28Q049.datum060.translatedRoot
    Elkies28.K28Q049.datum058.exponent Elkies28.K28Q049.datum059.exponent Elkies28.K28Q049.datum060.exponent
    Elkies28.K28Q049.datum058.root Elkies28.K28Q049.datum059.root Elkies28.K28Q049.datum060.root
    37075 37076 37077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum058 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum058 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum059 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum059 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum060 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum060 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum060 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139835) =
      [(37075, 2), (37076, 2), (37077, 2)])

/-- Fully split scalar CSR row 139836, above 442691. -/
theorem row_139836 : ordinaryPi (FullData.A.row (139836 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442691) := ⟨Elkies28.K28Q049.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139836 : Fin 149155) 442691
    Elkies28.K28Q049.datum061.translatedRoot Elkies28.K28Q049.datum062.translatedRoot Elkies28.K28Q049.datum063.translatedRoot
    Elkies28.K28Q049.datum061.exponent Elkies28.K28Q049.datum062.exponent Elkies28.K28Q049.datum063.exponent
    Elkies28.K28Q049.datum061.root Elkies28.K28Q049.datum062.root Elkies28.K28Q049.datum063.root
    37078 37079 37080
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum061 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum061 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum062 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum062 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum062 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum063 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum063 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37080, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139836) =
      [(37078, 2), (37079, 2), (37080, 2)])

/-- Fully split scalar CSR row 139837, above 442699. -/
theorem row_139837 : ordinaryPi (FullData.A.row (139837 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442699) := ⟨Elkies28.K28Q049.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139837 : Fin 149155) 442699
    Elkies28.K28Q049.datum064.translatedRoot Elkies28.K28Q049.datum065.translatedRoot Elkies28.K28Q049.datum066.translatedRoot
    Elkies28.K28Q049.datum064.exponent Elkies28.K28Q049.datum065.exponent Elkies28.K28Q049.datum066.exponent
    Elkies28.K28Q049.datum064.root Elkies28.K28Q049.datum065.root Elkies28.K28Q049.datum066.root
    37081 37082 37083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum064 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum064 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum065 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum065 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum066 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum066 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139837) =
      [(37081, 2), (37082, 2), (37083, 2)])

/-- Fully split scalar CSR row 139838, above 442817. -/
theorem row_139838 : ordinaryPi (FullData.A.row (139838 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442817) := ⟨Elkies28.K28Q049.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139838 : Fin 149155) 442817
    Elkies28.K28Q049.datum075.translatedRoot Elkies28.K28Q049.datum076.translatedRoot Elkies28.K28Q049.datum077.translatedRoot
    Elkies28.K28Q049.datum075.exponent Elkies28.K28Q049.datum076.exponent Elkies28.K28Q049.datum077.exponent
    Elkies28.K28Q049.datum075.root Elkies28.K28Q049.datum076.root Elkies28.K28Q049.datum077.root
    37092 37093 37094
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum075 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum075 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum075 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum076 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum076 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum077 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum077 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37094, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139838) =
      [(37092, 2), (37093, 2), (37094, 2)])

/-- Fully split scalar CSR row 139839, above 442837. -/
theorem row_139839 : ordinaryPi (FullData.A.row (139839 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 442837) := ⟨Elkies28.K28Q049.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139839 : Fin 149155) 442837
    Elkies28.K28Q049.datum081.translatedRoot Elkies28.K28Q049.datum082.translatedRoot Elkies28.K28Q049.datum083.translatedRoot
    Elkies28.K28Q049.datum081.exponent Elkies28.K28Q049.datum082.exponent Elkies28.K28Q049.datum083.exponent
    Elkies28.K28Q049.datum081.root Elkies28.K28Q049.datum082.root Elkies28.K28Q049.datum083.root
    37098 37099 37100
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum081 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum081 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum082 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum082 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum082 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum083 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum083 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37100, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139839) =
      [(37098, 2), (37099, 2), (37100, 2)])

/-- Fully split scalar CSR row 139840, above 443129. -/
theorem row_139840 : ordinaryPi (FullData.A.row (139840 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 443129) := ⟨Elkies28.K28Q049.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139840 : Fin 149155) 443129
    Elkies28.K28Q049.datum100.translatedRoot Elkies28.K28Q049.datum101.translatedRoot Elkies28.K28Q049.datum102.translatedRoot
    Elkies28.K28Q049.datum100.exponent Elkies28.K28Q049.datum101.exponent Elkies28.K28Q049.datum102.exponent
    Elkies28.K28Q049.datum100.root Elkies28.K28Q049.datum101.root Elkies28.K28Q049.datum102.root
    37117 37118 37119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum100 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum100 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum100 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum101 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum101 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum102 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum102 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum102 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139840) =
      [(37117, 2), (37118, 2), (37119, 2)])

/-- Fully split scalar CSR row 139841, above 443147. -/
theorem row_139841 : ordinaryPi (FullData.A.row (139841 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 443147) := ⟨Elkies28.K28Q049.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139841 : Fin 149155) 443147
    Elkies28.K28Q049.datum103.translatedRoot Elkies28.K28Q049.datum104.translatedRoot Elkies28.K28Q049.datum105.translatedRoot
    Elkies28.K28Q049.datum103.exponent Elkies28.K28Q049.datum104.exponent Elkies28.K28Q049.datum105.exponent
    Elkies28.K28Q049.datum103.root Elkies28.K28Q049.datum104.root Elkies28.K28Q049.datum105.root
    37120 37121 37122
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum103 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum103 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum103 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum104 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum104 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum104 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum105 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum105 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum105 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37122, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139841) =
      [(37120, 2), (37121, 2), (37122, 2)])

/-- Fully split scalar CSR row 139842, above 443159. -/
theorem row_139842 : ordinaryPi (FullData.A.row (139842 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 443159) := ⟨Elkies28.K28Q049.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139842 : Fin 149155) 443159
    Elkies28.K28Q049.datum106.translatedRoot Elkies28.K28Q049.datum107.translatedRoot Elkies28.K28Q049.datum108.translatedRoot
    Elkies28.K28Q049.datum106.exponent Elkies28.K28Q049.datum107.exponent Elkies28.K28Q049.datum108.exponent
    Elkies28.K28Q049.datum106.root Elkies28.K28Q049.datum107.root Elkies28.K28Q049.datum108.root
    37123 37124 37125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum106 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum106 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum106 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum107 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum107 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum107 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum108 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum108 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum108 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139842) =
      [(37123, 2), (37124, 2), (37125, 2)])

/-- Fully split scalar CSR row 139843, above 443293. -/
theorem row_139843 : ordinaryPi (FullData.A.row (139843 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 443293) := ⟨Elkies28.K28Q049.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139843 : Fin 149155) 443293
    Elkies28.K28Q049.datum118.translatedRoot Elkies28.K28Q049.datum119.translatedRoot Elkies28.K28Q049.datum120.translatedRoot
    Elkies28.K28Q049.datum118.exponent Elkies28.K28Q049.datum119.exponent Elkies28.K28Q049.datum120.exponent
    Elkies28.K28Q049.datum118.root Elkies28.K28Q049.datum119.root Elkies28.K28Q049.datum120.root
    37135 37136 37137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum118 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum118 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum118 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum119 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum119 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum119 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum120 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum120 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139843) =
      [(37135, 2), (37136, 2), (37137, 2)])

/-- Fully split scalar CSR row 139844, above 443341. -/
theorem row_139844 : ordinaryPi (FullData.A.row (139844 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 443341) := ⟨Elkies28.K28Q049.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139844 : Fin 149155) 443341
    Elkies28.K28Q049.datum121.translatedRoot Elkies28.K28Q049.datum122.translatedRoot Elkies28.K28Q049.datum123.translatedRoot
    Elkies28.K28Q049.datum121.exponent Elkies28.K28Q049.datum122.exponent Elkies28.K28Q049.datum123.exponent
    Elkies28.K28Q049.datum121.root Elkies28.K28Q049.datum122.root Elkies28.K28Q049.datum123.root
    37138 37139 37140
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum121 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum121 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum122 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum122 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum123 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum123 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37140, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139844) =
      [(37138, 2), (37139, 2), (37140, 2)])

/-- Fully split scalar CSR row 139845, above 443363. -/
theorem row_139845 : ordinaryPi (FullData.A.row (139845 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 443363) := ⟨Elkies28.K28Q049.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139845 : Fin 149155) 443363
    Elkies28.K28Q049.datum126.translatedRoot Elkies28.K28Q049.datum127.translatedRoot Elkies28.K28Q049.datum128.translatedRoot
    Elkies28.K28Q049.datum126.exponent Elkies28.K28Q049.datum127.exponent Elkies28.K28Q049.datum128.exponent
    Elkies28.K28Q049.datum126.root Elkies28.K28Q049.datum127.root Elkies28.K28Q049.datum128.root
    37143 37144 37145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum126 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum126 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum126 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum127 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum127 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum128 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum128 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139845) =
      [(37143, 2), (37144, 2), (37145, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
