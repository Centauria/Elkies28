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
/-- Fully split scalar CSR row 136746, above 206933. -/
theorem row_136746 : ordinaryPi (FullData.A.row (136746 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 206933) := ⟨Elkies28.K28Q002.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136746 : Fin 149155) 206933
    Elkies28.K28Q002.datum338.translatedRoot Elkies28.K28Q002.datum339.translatedRoot Elkies28.K28Q002.datum340.translatedRoot
    Elkies28.K28Q002.datum338.exponent Elkies28.K28Q002.datum339.exponent Elkies28.K28Q002.datum340.exponent
    Elkies28.K28Q002.datum338.root Elkies28.K28Q002.datum339.root Elkies28.K28Q002.datum340.root
    18555 18556 18557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum338 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum338 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum338 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum339 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum339 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum339 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum340 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum340 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum340 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136746) =
      [(18555, 2), (18556, 2), (18557, 2)])

/-- Fully split scalar CSR row 136747, above 207013. -/
theorem row_136747 : ordinaryPi (FullData.A.row (136747 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 207013) := ⟨Elkies28.K28Q002.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136747 : Fin 149155) 207013
    Elkies28.K28Q002.datum342.translatedRoot Elkies28.K28Q002.datum343.translatedRoot Elkies28.K28Q002.datum344.translatedRoot
    Elkies28.K28Q002.datum342.exponent Elkies28.K28Q002.datum343.exponent Elkies28.K28Q002.datum344.exponent
    Elkies28.K28Q002.datum342.root Elkies28.K28Q002.datum343.root Elkies28.K28Q002.datum344.root
    18559 18560 18561
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum342 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum342 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum342 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum343 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum343 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum343 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum344 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum344 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18561, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136747) =
      [(18559, 2), (18560, 2), (18561, 2)])

/-- Fully split scalar CSR row 136748, above 207127. -/
theorem row_136748 : ordinaryPi (FullData.A.row (136748 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 207127) := ⟨Elkies28.K28Q002.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136748 : Fin 149155) 207127
    Elkies28.K28Q002.datum349.translatedRoot Elkies28.K28Q002.datum350.translatedRoot Elkies28.K28Q002.datum351.translatedRoot
    Elkies28.K28Q002.datum349.exponent Elkies28.K28Q002.datum350.exponent Elkies28.K28Q002.datum351.exponent
    Elkies28.K28Q002.datum349.root Elkies28.K28Q002.datum350.root Elkies28.K28Q002.datum351.root
    18566 18567 18568
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum349 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum349 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum349 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum350 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum350 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum350 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum351 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum351 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum351 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18568, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136748) =
      [(18566, 2), (18567, 2), (18568, 2)])

/-- Fully split scalar CSR row 136749, above 207139. -/
theorem row_136749 : ordinaryPi (FullData.A.row (136749 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 207139) := ⟨Elkies28.K28Q002.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136749 : Fin 149155) 207139
    Elkies28.K28Q002.datum352.translatedRoot Elkies28.K28Q002.datum353.translatedRoot Elkies28.K28Q002.datum354.translatedRoot
    Elkies28.K28Q002.datum352.exponent Elkies28.K28Q002.datum353.exponent Elkies28.K28Q002.datum354.exponent
    Elkies28.K28Q002.datum352.root Elkies28.K28Q002.datum353.root Elkies28.K28Q002.datum354.root
    18569 18570 18571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum352 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum352 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum352 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum353 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum353 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum353 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum354 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum354 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum354 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136749) =
      [(18569, 2), (18570, 2), (18571, 2)])

/-- Fully split scalar CSR row 136750, above 207287. -/
theorem row_136750 : ordinaryPi (FullData.A.row (136750 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 207287) := ⟨Elkies28.K28Q002.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136750 : Fin 149155) 207287
    Elkies28.K28Q002.datum360.translatedRoot Elkies28.K28Q002.datum361.translatedRoot Elkies28.K28Q002.datum362.translatedRoot
    Elkies28.K28Q002.datum360.exponent Elkies28.K28Q002.datum361.exponent Elkies28.K28Q002.datum362.exponent
    Elkies28.K28Q002.datum360.root Elkies28.K28Q002.datum361.root Elkies28.K28Q002.datum362.root
    18577 18578 18579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum360 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum360 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum360 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum361 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum361 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum361 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum362 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum362 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum362 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136750) =
      [(18577, 2), (18578, 2), (18579, 2)])

/-- Fully split scalar CSR row 136751, above 207377. -/
theorem row_136751 : ordinaryPi (FullData.A.row (136751 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 207377) := ⟨Elkies28.K28Q002.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136751 : Fin 149155) 207377
    Elkies28.K28Q002.datum370.translatedRoot Elkies28.K28Q002.datum371.translatedRoot Elkies28.K28Q002.datum372.translatedRoot
    Elkies28.K28Q002.datum370.exponent Elkies28.K28Q002.datum371.exponent Elkies28.K28Q002.datum372.exponent
    Elkies28.K28Q002.datum370.root Elkies28.K28Q002.datum371.root Elkies28.K28Q002.datum372.root
    18587 18588 18589
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum370 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum370 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum370 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum371 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum371 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum371 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum372 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum372 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum372 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18589, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136751) =
      [(18587, 2), (18588, 2), (18589, 2)])

/-- Fully split scalar CSR row 136752, above 207433. -/
theorem row_136752 : ordinaryPi (FullData.A.row (136752 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 207433) := ⟨Elkies28.K28Q002.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136752 : Fin 149155) 207433
    Elkies28.K28Q002.datum374.translatedRoot Elkies28.K28Q002.datum375.translatedRoot Elkies28.K28Q002.datum376.translatedRoot
    Elkies28.K28Q002.datum374.exponent Elkies28.K28Q002.datum375.exponent Elkies28.K28Q002.datum376.exponent
    Elkies28.K28Q002.datum374.root Elkies28.K28Q002.datum375.root Elkies28.K28Q002.datum376.root
    18591 18592 18593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum374 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum374 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum374 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum375 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum375 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum375 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum376 ∈ Elkies28.K28C092.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum376 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum376 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136752) =
      [(18591, 2), (18592, 2), (18593, 2)])

/-- Fully split scalar CSR row 136753, above 207509. -/
theorem row_136753 : ordinaryPi (FullData.A.row (136753 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 207509) := ⟨Elkies28.K28Q002.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136753 : Fin 149155) 207509
    Elkies28.K28Q002.datum384.translatedRoot Elkies28.K28Q002.datum385.translatedRoot Elkies28.K28Q002.datum386.translatedRoot
    Elkies28.K28Q002.datum384.exponent Elkies28.K28Q002.datum385.exponent Elkies28.K28Q002.datum386.exponent
    Elkies28.K28Q002.datum384.root Elkies28.K28Q002.datum385.root Elkies28.K28Q002.datum386.root
    18601 18602 18603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum384 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum384 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum384 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum385 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum385 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum385 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum386 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum386 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum386 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136753) =
      [(18601, 2), (18602, 2), (18603, 2)])

/-- Fully split scalar CSR row 136754, above 207563. -/
theorem row_136754 : ordinaryPi (FullData.A.row (136754 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 207563) := ⟨Elkies28.K28Q002.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136754 : Fin 149155) 207563
    Elkies28.K28Q002.datum391.translatedRoot Elkies28.K28Q002.datum392.translatedRoot Elkies28.K28Q002.datum393.translatedRoot
    Elkies28.K28Q002.datum391.exponent Elkies28.K28Q002.datum392.exponent Elkies28.K28Q002.datum393.exponent
    Elkies28.K28Q002.datum391.root Elkies28.K28Q002.datum392.root Elkies28.K28Q002.datum393.root
    18608 18609 18610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum391 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum391 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum391 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum392 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum392 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum392 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum393 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum393 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum393 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136754) =
      [(18608, 2), (18609, 2), (18610, 2)])

/-- Fully split scalar CSR row 136755, above 207629. -/
theorem row_136755 : ordinaryPi (FullData.A.row (136755 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 207629) := ⟨Elkies28.K28Q002.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136755 : Fin 149155) 207629
    Elkies28.K28Q002.datum396.translatedRoot Elkies28.K28Q002.datum397.translatedRoot Elkies28.K28Q002.datum398.translatedRoot
    Elkies28.K28Q002.datum396.exponent Elkies28.K28Q002.datum397.exponent Elkies28.K28Q002.datum398.exponent
    Elkies28.K28Q002.datum396.root Elkies28.K28Q002.datum397.root Elkies28.K28Q002.datum398.root
    18613 18614 18615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum396 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum396 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum396 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum397 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum397 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum397 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum398 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum398 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum398 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136755) =
      [(18613, 2), (18614, 2), (18615, 2)])

/-- Fully split scalar CSR row 136756, above 207769. -/
theorem row_136756 : ordinaryPi (FullData.A.row (136756 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 207769) := ⟨Elkies28.K28Q003.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136756 : Fin 149155) 207769
    Elkies28.K28Q003.datum004.translatedRoot Elkies28.K28Q003.datum005.translatedRoot Elkies28.K28Q003.datum006.translatedRoot
    Elkies28.K28Q003.datum004.exponent Elkies28.K28Q003.datum005.exponent Elkies28.K28Q003.datum006.exponent
    Elkies28.K28Q003.datum004.root Elkies28.K28Q003.datum005.root Elkies28.K28Q003.datum006.root
    18621 18622 18623
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum004 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum004 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum005 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum005 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum006 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum006 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18623, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136756) =
      [(18621, 2), (18622, 2), (18623, 2)])

/-- Fully split scalar CSR row 136757, above 207941. -/
theorem row_136757 : ordinaryPi (FullData.A.row (136757 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 207941) := ⟨Elkies28.K28Q003.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136757 : Fin 149155) 207941
    Elkies28.K28Q003.datum012.translatedRoot Elkies28.K28Q003.datum013.translatedRoot Elkies28.K28Q003.datum014.translatedRoot
    Elkies28.K28Q003.datum012.exponent Elkies28.K28Q003.datum013.exponent Elkies28.K28Q003.datum014.exponent
    Elkies28.K28Q003.datum012.root Elkies28.K28Q003.datum013.root Elkies28.K28Q003.datum014.root
    18629 18630 18631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum012 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum012 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum013 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum013 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum014 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum014 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136757) =
      [(18629, 2), (18630, 2), (18631, 2)])

/-- Fully split scalar CSR row 136758, above 207973. -/
theorem row_136758 : ordinaryPi (FullData.A.row (136758 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 207973) := ⟨Elkies28.K28Q003.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136758 : Fin 149155) 207973
    Elkies28.K28Q003.datum018.translatedRoot Elkies28.K28Q003.datum019.translatedRoot Elkies28.K28Q003.datum020.translatedRoot
    Elkies28.K28Q003.datum018.exponent Elkies28.K28Q003.datum019.exponent Elkies28.K28Q003.datum020.exponent
    Elkies28.K28Q003.datum018.root Elkies28.K28Q003.datum019.root Elkies28.K28Q003.datum020.root
    18635 18636 18637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum018 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum018 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum019 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum019 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum020 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum020 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136758) =
      [(18635, 2), (18636, 2), (18637, 2)])

/-- Fully split scalar CSR row 136759, above 208073. -/
theorem row_136759 : ordinaryPi (FullData.A.row (136759 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208073) := ⟨Elkies28.K28Q003.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136759 : Fin 149155) 208073
    Elkies28.K28Q003.datum026.translatedRoot Elkies28.K28Q003.datum027.translatedRoot Elkies28.K28Q003.datum028.translatedRoot
    Elkies28.K28Q003.datum026.exponent Elkies28.K28Q003.datum027.exponent Elkies28.K28Q003.datum028.exponent
    Elkies28.K28Q003.datum026.root Elkies28.K28Q003.datum027.root Elkies28.K28Q003.datum028.root
    18643 18644 18645
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum026 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum026 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum027 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum027 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum028 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum028 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18645, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136759) =
      [(18643, 2), (18644, 2), (18645, 2)])

/-- Fully split scalar CSR row 136760, above 208121. -/
theorem row_136760 : ordinaryPi (FullData.A.row (136760 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208121) := ⟨Elkies28.K28Q003.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136760 : Fin 149155) 208121
    Elkies28.K28Q003.datum029.translatedRoot Elkies28.K28Q003.datum030.translatedRoot Elkies28.K28Q003.datum031.translatedRoot
    Elkies28.K28Q003.datum029.exponent Elkies28.K28Q003.datum030.exponent Elkies28.K28Q003.datum031.exponent
    Elkies28.K28Q003.datum029.root Elkies28.K28Q003.datum030.root Elkies28.K28Q003.datum031.root
    18646 18647 18648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum029 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum029 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum030 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum030 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum031 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum031 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136760) =
      [(18646, 2), (18647, 2), (18648, 2)])

/-- Fully split scalar CSR row 136761, above 208223. -/
theorem row_136761 : ordinaryPi (FullData.A.row (136761 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208223) := ⟨Elkies28.K28Q003.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136761 : Fin 149155) 208223
    Elkies28.K28Q003.datum038.translatedRoot Elkies28.K28Q003.datum039.translatedRoot Elkies28.K28Q003.datum040.translatedRoot
    Elkies28.K28Q003.datum038.exponent Elkies28.K28Q003.datum039.exponent Elkies28.K28Q003.datum040.exponent
    Elkies28.K28Q003.datum038.root Elkies28.K28Q003.datum039.root Elkies28.K28Q003.datum040.root
    18655 18656 18657
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum038 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum038 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum038 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum039 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum039 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum039 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum040 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum040 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18657, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136761) =
      [(18655, 2), (18656, 2), (18657, 2)])

/-- Fully split scalar CSR row 136762, above 208231. -/
theorem row_136762 : ordinaryPi (FullData.A.row (136762 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208231) := ⟨Elkies28.K28Q003.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136762 : Fin 149155) 208231
    Elkies28.K28Q003.datum041.translatedRoot Elkies28.K28Q003.datum042.translatedRoot Elkies28.K28Q003.datum043.translatedRoot
    Elkies28.K28Q003.datum041.exponent Elkies28.K28Q003.datum042.exponent Elkies28.K28Q003.datum043.exponent
    Elkies28.K28Q003.datum041.root Elkies28.K28Q003.datum042.root Elkies28.K28Q003.datum043.root
    18658 18659 18660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum041 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum041 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum042 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum042 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum043 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum043 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136762) =
      [(18658, 2), (18659, 2), (18660, 2)])

/-- Fully split scalar CSR row 136763, above 208291. -/
theorem row_136763 : ordinaryPi (FullData.A.row (136763 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208291) := ⟨Elkies28.K28Q003.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136763 : Fin 149155) 208291
    Elkies28.K28Q003.datum046.translatedRoot Elkies28.K28Q003.datum047.translatedRoot Elkies28.K28Q003.datum048.translatedRoot
    Elkies28.K28Q003.datum046.exponent Elkies28.K28Q003.datum047.exponent Elkies28.K28Q003.datum048.exponent
    Elkies28.K28Q003.datum046.root Elkies28.K28Q003.datum047.root Elkies28.K28Q003.datum048.root
    18663 18664 18665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum046 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum046 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum047 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum047 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum047 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum048 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum048 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136763) =
      [(18663, 2), (18664, 2), (18665, 2)])

/-- Fully split scalar CSR row 136764, above 208387. -/
theorem row_136764 : ordinaryPi (FullData.A.row (136764 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208387) := ⟨Elkies28.K28Q003.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136764 : Fin 149155) 208387
    Elkies28.K28Q003.datum052.translatedRoot Elkies28.K28Q003.datum053.translatedRoot Elkies28.K28Q003.datum054.translatedRoot
    Elkies28.K28Q003.datum052.exponent Elkies28.K28Q003.datum053.exponent Elkies28.K28Q003.datum054.exponent
    Elkies28.K28Q003.datum052.root Elkies28.K28Q003.datum053.root Elkies28.K28Q003.datum054.root
    18669 18670 18671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum052 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum052 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum052 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum053 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum053 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum054 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum054 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136764) =
      [(18669, 2), (18670, 2), (18671, 2)])

/-- Fully split scalar CSR row 136765, above 208409. -/
theorem row_136765 : ordinaryPi (FullData.A.row (136765 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208409) := ⟨Elkies28.K28Q003.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136765 : Fin 149155) 208409
    Elkies28.K28Q003.datum056.translatedRoot Elkies28.K28Q003.datum057.translatedRoot Elkies28.K28Q003.datum058.translatedRoot
    Elkies28.K28Q003.datum056.exponent Elkies28.K28Q003.datum057.exponent Elkies28.K28Q003.datum058.exponent
    Elkies28.K28Q003.datum056.root Elkies28.K28Q003.datum057.root Elkies28.K28Q003.datum058.root
    18673 18674 18675
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum056 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum056 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum057 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum057 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum057 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum058 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum058 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum058 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18675, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136765) =
      [(18673, 2), (18674, 2), (18675, 2)])

/-- Fully split scalar CSR row 136766, above 208489. -/
theorem row_136766 : ordinaryPi (FullData.A.row (136766 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208489) := ⟨Elkies28.K28Q003.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136766 : Fin 149155) 208489
    Elkies28.K28Q003.datum060.translatedRoot Elkies28.K28Q003.datum061.translatedRoot Elkies28.K28Q003.datum062.translatedRoot
    Elkies28.K28Q003.datum060.exponent Elkies28.K28Q003.datum061.exponent Elkies28.K28Q003.datum062.exponent
    Elkies28.K28Q003.datum060.root Elkies28.K28Q003.datum061.root Elkies28.K28Q003.datum062.root
    18677 18678 18679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum060 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum060 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum061 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum061 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum062 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum062 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136766) =
      [(18677, 2), (18678, 2), (18679, 2)])

/-- Fully split scalar CSR row 136767, above 208511. -/
theorem row_136767 : ordinaryPi (FullData.A.row (136767 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208511) := ⟨Elkies28.K28Q003.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136767 : Fin 149155) 208511
    Elkies28.K28Q003.datum065.translatedRoot Elkies28.K28Q003.datum066.translatedRoot Elkies28.K28Q003.datum067.translatedRoot
    Elkies28.K28Q003.datum065.exponent Elkies28.K28Q003.datum066.exponent Elkies28.K28Q003.datum067.exponent
    Elkies28.K28Q003.datum065.root Elkies28.K28Q003.datum066.root Elkies28.K28Q003.datum067.root
    18682 18683 18684
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum065 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum065 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum066 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum066 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum067 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum067 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18684, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136767) =
      [(18682, 2), (18683, 2), (18684, 2)])

/-- Fully split scalar CSR row 136768, above 208519. -/
theorem row_136768 : ordinaryPi (FullData.A.row (136768 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208519) := ⟨Elkies28.K28Q003.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136768 : Fin 149155) 208519
    Elkies28.K28Q003.datum069.translatedRoot Elkies28.K28Q003.datum070.translatedRoot Elkies28.K28Q003.datum071.translatedRoot
    Elkies28.K28Q003.datum069.exponent Elkies28.K28Q003.datum070.exponent Elkies28.K28Q003.datum071.exponent
    Elkies28.K28Q003.datum069.root Elkies28.K28Q003.datum070.root Elkies28.K28Q003.datum071.root
    18686 18687 18688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum069 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum069 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum070 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum070 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum071 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum071 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136768) =
      [(18686, 2), (18687, 2), (18688, 2)])

/-- Fully split scalar CSR row 136769, above 208577. -/
theorem row_136769 : ordinaryPi (FullData.A.row (136769 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208577) := ⟨Elkies28.K28Q003.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136769 : Fin 149155) 208577
    Elkies28.K28Q003.datum072.translatedRoot Elkies28.K28Q003.datum073.translatedRoot Elkies28.K28Q003.datum074.translatedRoot
    Elkies28.K28Q003.datum072.exponent Elkies28.K28Q003.datum073.exponent Elkies28.K28Q003.datum074.exponent
    Elkies28.K28Q003.datum072.root Elkies28.K28Q003.datum073.root Elkies28.K28Q003.datum074.root
    18689 18690 18691
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum072 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum072 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum073 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum073 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum073 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum074 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum074 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18691, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136769) =
      [(18689, 2), (18690, 2), (18691, 2)])

/-- Fully split scalar CSR row 136770, above 208591. -/
theorem row_136770 : ordinaryPi (FullData.A.row (136770 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208591) := ⟨Elkies28.K28Q003.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136770 : Fin 149155) 208591
    Elkies28.K28Q003.datum076.translatedRoot Elkies28.K28Q003.datum077.translatedRoot Elkies28.K28Q003.datum078.translatedRoot
    Elkies28.K28Q003.datum076.exponent Elkies28.K28Q003.datum077.exponent Elkies28.K28Q003.datum078.exponent
    Elkies28.K28Q003.datum076.root Elkies28.K28Q003.datum077.root Elkies28.K28Q003.datum078.root
    18693 18694 18695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum076 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum076 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum077 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum077 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum077 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum078 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum078 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum078 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136770) =
      [(18693, 2), (18694, 2), (18695, 2)])

/-- Fully split scalar CSR row 136771, above 208843. -/
theorem row_136771 : ordinaryPi (FullData.A.row (136771 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208843) := ⟨Elkies28.K28Q003.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136771 : Fin 149155) 208843
    Elkies28.K28Q003.datum088.translatedRoot Elkies28.K28Q003.datum089.translatedRoot Elkies28.K28Q003.datum090.translatedRoot
    Elkies28.K28Q003.datum088.exponent Elkies28.K28Q003.datum089.exponent Elkies28.K28Q003.datum090.exponent
    Elkies28.K28Q003.datum088.root Elkies28.K28Q003.datum089.root Elkies28.K28Q003.datum090.root
    18705 18706 18707
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum088 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum088 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum088 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum089 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum089 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum089 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum090 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum090 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18707, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136771) =
      [(18705, 2), (18706, 2), (18707, 2)])

/-- Fully split scalar CSR row 136772, above 208889. -/
theorem row_136772 : ordinaryPi (FullData.A.row (136772 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208889) := ⟨Elkies28.K28Q003.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136772 : Fin 149155) 208889
    Elkies28.K28Q003.datum092.translatedRoot Elkies28.K28Q003.datum093.translatedRoot Elkies28.K28Q003.datum094.translatedRoot
    Elkies28.K28Q003.datum092.exponent Elkies28.K28Q003.datum093.exponent Elkies28.K28Q003.datum094.exponent
    Elkies28.K28Q003.datum092.root Elkies28.K28Q003.datum093.root Elkies28.K28Q003.datum094.root
    18709 18710 18711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum092 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum092 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum093 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum093 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum094 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum094 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136772) =
      [(18709, 2), (18710, 2), (18711, 2)])

/-- Fully split scalar CSR row 136773, above 208997. -/
theorem row_136773 : ordinaryPi (FullData.A.row (136773 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 208997) := ⟨Elkies28.K28Q003.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136773 : Fin 149155) 208997
    Elkies28.K28Q003.datum102.translatedRoot Elkies28.K28Q003.datum103.translatedRoot Elkies28.K28Q003.datum104.translatedRoot
    Elkies28.K28Q003.datum102.exponent Elkies28.K28Q003.datum103.exponent Elkies28.K28Q003.datum104.exponent
    Elkies28.K28Q003.datum102.root Elkies28.K28Q003.datum103.root Elkies28.K28Q003.datum104.root
    18719 18720 18721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum102 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum102 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum103 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum103 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum104 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum104 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136773) =
      [(18719, 2), (18720, 2), (18721, 2)])

/-- Fully split scalar CSR row 136774, above 209063. -/
theorem row_136774 : ordinaryPi (FullData.A.row (136774 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 209063) := ⟨Elkies28.K28Q003.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136774 : Fin 149155) 209063
    Elkies28.K28Q003.datum107.translatedRoot Elkies28.K28Q003.datum108.translatedRoot Elkies28.K28Q003.datum109.translatedRoot
    Elkies28.K28Q003.datum107.exponent Elkies28.K28Q003.datum108.exponent Elkies28.K28Q003.datum109.exponent
    Elkies28.K28Q003.datum107.root Elkies28.K28Q003.datum108.root Elkies28.K28Q003.datum109.root
    18724 18725 18726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum107 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum107 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum108 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum108 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum109 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum109 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136774) =
      [(18724, 2), (18725, 2), (18726, 2)])

/-- Fully split scalar CSR row 136775, above 209123. -/
theorem row_136775 : ordinaryPi (FullData.A.row (136775 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 209123) := ⟨Elkies28.K28Q003.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136775 : Fin 149155) 209123
    Elkies28.K28Q003.datum110.translatedRoot Elkies28.K28Q003.datum111.translatedRoot Elkies28.K28Q003.datum112.translatedRoot
    Elkies28.K28Q003.datum110.exponent Elkies28.K28Q003.datum111.exponent Elkies28.K28Q003.datum112.exponent
    Elkies28.K28Q003.datum110.root Elkies28.K28Q003.datum111.root Elkies28.K28Q003.datum112.root
    18727 18728 18729
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum110 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum110 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum111 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum111 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum112 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum112 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18729, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136775) =
      [(18727, 2), (18728, 2), (18729, 2)])

/-- Fully split scalar CSR row 136776, above 209257. -/
theorem row_136776 : ordinaryPi (FullData.A.row (136776 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 209257) := ⟨Elkies28.K28Q003.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136776 : Fin 149155) 209257
    Elkies28.K28Q003.datum119.translatedRoot Elkies28.K28Q003.datum120.translatedRoot Elkies28.K28Q003.datum121.translatedRoot
    Elkies28.K28Q003.datum119.exponent Elkies28.K28Q003.datum120.exponent Elkies28.K28Q003.datum121.exponent
    Elkies28.K28Q003.datum119.root Elkies28.K28Q003.datum120.root Elkies28.K28Q003.datum121.root
    18736 18737 18738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum119 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum119 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum119 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum120 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum120 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum120 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum121 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum121 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum121 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136776) =
      [(18736, 2), (18737, 2), (18738, 2)])

/-- Fully split scalar CSR row 136777, above 209353. -/
theorem row_136777 : ordinaryPi (FullData.A.row (136777 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 209353) := ⟨Elkies28.K28Q003.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136777 : Fin 149155) 209353
    Elkies28.K28Q003.datum124.translatedRoot Elkies28.K28Q003.datum125.translatedRoot Elkies28.K28Q003.datum126.translatedRoot
    Elkies28.K28Q003.datum124.exponent Elkies28.K28Q003.datum125.exponent Elkies28.K28Q003.datum126.exponent
    Elkies28.K28Q003.datum124.root Elkies28.K28Q003.datum125.root Elkies28.K28Q003.datum126.root
    18741 18742 18743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum124 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum124 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum125 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum125 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum126 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum126 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136777) =
      [(18741, 2), (18742, 2), (18743, 2)])

/-- Fully split scalar CSR row 136778, above 209371. -/
theorem row_136778 : ordinaryPi (FullData.A.row (136778 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 209371) := ⟨Elkies28.K28Q003.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136778 : Fin 149155) 209371
    Elkies28.K28Q003.datum128.translatedRoot Elkies28.K28Q003.datum129.translatedRoot Elkies28.K28Q003.datum130.translatedRoot
    Elkies28.K28Q003.datum128.exponent Elkies28.K28Q003.datum129.exponent Elkies28.K28Q003.datum130.exponent
    Elkies28.K28Q003.datum128.root Elkies28.K28Q003.datum129.root Elkies28.K28Q003.datum130.root
    18745 18746 18747
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum128 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum128 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum128 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum129 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum129 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum130 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum130 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18747, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136778) =
      [(18745, 2), (18746, 2), (18747, 2)])

/-- Fully split scalar CSR row 136779, above 209401. -/
theorem row_136779 : ordinaryPi (FullData.A.row (136779 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 209401) := ⟨Elkies28.K28Q003.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136779 : Fin 149155) 209401
    Elkies28.K28Q003.datum133.translatedRoot Elkies28.K28Q003.datum134.translatedRoot Elkies28.K28Q003.datum135.translatedRoot
    Elkies28.K28Q003.datum133.exponent Elkies28.K28Q003.datum134.exponent Elkies28.K28Q003.datum135.exponent
    Elkies28.K28Q003.datum133.root Elkies28.K28Q003.datum134.root Elkies28.K28Q003.datum135.root
    18750 18751 18752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum133 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum133 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum134 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum134 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum135 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum135 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136779) =
      [(18750, 2), (18751, 2), (18752, 2)])

/-- Fully split scalar CSR row 136780, above 209471. -/
theorem row_136780 : ordinaryPi (FullData.A.row (136780 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 209471) := ⟨Elkies28.K28Q003.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136780 : Fin 149155) 209471
    Elkies28.K28Q003.datum138.translatedRoot Elkies28.K28Q003.datum139.translatedRoot Elkies28.K28Q003.datum140.translatedRoot
    Elkies28.K28Q003.datum138.exponent Elkies28.K28Q003.datum139.exponent Elkies28.K28Q003.datum140.exponent
    Elkies28.K28Q003.datum138.root Elkies28.K28Q003.datum139.root Elkies28.K28Q003.datum140.root
    18755 18756 18757
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum138 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum138 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum139 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum139 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum140 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum140 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18757, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136780) =
      [(18755, 2), (18756, 2), (18757, 2)])

/-- Fully split scalar CSR row 136781, above 209497. -/
theorem row_136781 : ordinaryPi (FullData.A.row (136781 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 209497) := ⟨Elkies28.K28Q003.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136781 : Fin 149155) 209497
    Elkies28.K28Q003.datum142.translatedRoot Elkies28.K28Q003.datum143.translatedRoot Elkies28.K28Q003.datum144.translatedRoot
    Elkies28.K28Q003.datum142.exponent Elkies28.K28Q003.datum143.exponent Elkies28.K28Q003.datum144.exponent
    Elkies28.K28Q003.datum142.root Elkies28.K28Q003.datum143.root Elkies28.K28Q003.datum144.root
    18759 18760 18761
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum142 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum142 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum143 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum143 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum144 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum144 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18761, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136781) =
      [(18759, 2), (18760, 2), (18761, 2)])

/-- Fully split scalar CSR row 136782, above 209567. -/
theorem row_136782 : ordinaryPi (FullData.A.row (136782 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 209567) := ⟨Elkies28.K28Q003.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136782 : Fin 149155) 209567
    Elkies28.K28Q003.datum148.translatedRoot Elkies28.K28Q003.datum149.translatedRoot Elkies28.K28Q003.datum150.translatedRoot
    Elkies28.K28Q003.datum148.exponent Elkies28.K28Q003.datum149.exponent Elkies28.K28Q003.datum150.exponent
    Elkies28.K28Q003.datum148.root Elkies28.K28Q003.datum149.root Elkies28.K28Q003.datum150.root
    18765 18766 18767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum148 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum148 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum148 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum149 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum149 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum150 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum150 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136782) =
      [(18765, 2), (18766, 2), (18767, 2)])

/-- Fully split scalar CSR row 136783, above 209579. -/
theorem row_136783 : ordinaryPi (FullData.A.row (136783 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 209579) := ⟨Elkies28.K28Q003.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136783 : Fin 149155) 209579
    Elkies28.K28Q003.datum151.translatedRoot Elkies28.K28Q003.datum152.translatedRoot Elkies28.K28Q003.datum153.translatedRoot
    Elkies28.K28Q003.datum151.exponent Elkies28.K28Q003.datum152.exponent Elkies28.K28Q003.datum153.exponent
    Elkies28.K28Q003.datum151.root Elkies28.K28Q003.datum152.root Elkies28.K28Q003.datum153.root
    18768 18769 18770
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum151 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum151 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum152 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum152 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum153 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum153 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18770, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136783) =
      [(18768, 2), (18769, 2), (18770, 2)])

/-- Fully split scalar CSR row 136784, above 209669. -/
theorem row_136784 : ordinaryPi (FullData.A.row (136784 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 209669) := ⟨Elkies28.K28Q003.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136784 : Fin 149155) 209669
    Elkies28.K28Q003.datum156.translatedRoot Elkies28.K28Q003.datum157.translatedRoot Elkies28.K28Q003.datum158.translatedRoot
    Elkies28.K28Q003.datum156.exponent Elkies28.K28Q003.datum157.exponent Elkies28.K28Q003.datum158.exponent
    Elkies28.K28Q003.datum156.root Elkies28.K28Q003.datum157.root Elkies28.K28Q003.datum158.root
    18773 18774 18775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum156 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum156 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum157 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum157 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum158 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum158 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136784) =
      [(18773, 2), (18774, 2), (18775, 2)])

/-- Fully split scalar CSR row 136785, above 209819. -/
theorem row_136785 : ordinaryPi (FullData.A.row (136785 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 209819) := ⟨Elkies28.K28Q003.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136785 : Fin 149155) 209819
    Elkies28.K28Q003.datum167.translatedRoot Elkies28.K28Q003.datum168.translatedRoot Elkies28.K28Q003.datum169.translatedRoot
    Elkies28.K28Q003.datum167.exponent Elkies28.K28Q003.datum168.exponent Elkies28.K28Q003.datum169.exponent
    Elkies28.K28Q003.datum167.root Elkies28.K28Q003.datum168.root Elkies28.K28Q003.datum169.root
    18784 18785 18786
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum167 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum167 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum168 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum168 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum169 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum169 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18786, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136785) =
      [(18784, 2), (18785, 2), (18786, 2)])

/-- Fully split scalar CSR row 136786, above 209939. -/
theorem row_136786 : ordinaryPi (FullData.A.row (136786 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 209939) := ⟨Elkies28.K28Q003.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136786 : Fin 149155) 209939
    Elkies28.K28Q003.datum173.translatedRoot Elkies28.K28Q003.datum174.translatedRoot Elkies28.K28Q003.datum175.translatedRoot
    Elkies28.K28Q003.datum173.exponent Elkies28.K28Q003.datum174.exponent Elkies28.K28Q003.datum175.exponent
    Elkies28.K28Q003.datum173.root Elkies28.K28Q003.datum174.root Elkies28.K28Q003.datum175.root
    18790 18791 18792
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum173 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum173 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum174 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum174 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum174 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum175 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum175 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum175 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18792, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136786) =
      [(18790, 2), (18791, 2), (18792, 2)])

/-- Fully split scalar CSR row 136787, above 209977. -/
theorem row_136787 : ordinaryPi (FullData.A.row (136787 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 209977) := ⟨Elkies28.K28Q003.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136787 : Fin 149155) 209977
    Elkies28.K28Q003.datum177.translatedRoot Elkies28.K28Q003.datum178.translatedRoot Elkies28.K28Q003.datum179.translatedRoot
    Elkies28.K28Q003.datum177.exponent Elkies28.K28Q003.datum178.exponent Elkies28.K28Q003.datum179.exponent
    Elkies28.K28Q003.datum177.root Elkies28.K28Q003.datum178.root Elkies28.K28Q003.datum179.root
    18794 18795 18796
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum177 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum177 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum177 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum178 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum178 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum178 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum179 ∈ Elkies28.K28C093.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum179 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum179 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18796, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136787) =
      [(18794, 2), (18795, 2), (18796, 2)])

/-- Fully split scalar CSR row 136788, above 210053. -/
theorem row_136788 : ordinaryPi (FullData.A.row (136788 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210053) := ⟨Elkies28.K28Q003.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136788 : Fin 149155) 210053
    Elkies28.K28Q003.datum185.translatedRoot Elkies28.K28Q003.datum186.translatedRoot Elkies28.K28Q003.datum187.translatedRoot
    Elkies28.K28Q003.datum185.exponent Elkies28.K28Q003.datum186.exponent Elkies28.K28Q003.datum187.exponent
    Elkies28.K28Q003.datum185.root Elkies28.K28Q003.datum186.root Elkies28.K28Q003.datum187.root
    18802 18803 18804
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum185 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum185 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum186 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum186 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum187 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum187 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18804, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136788) =
      [(18802, 2), (18803, 2), (18804, 2)])

/-- Fully split scalar CSR row 136789, above 210127. -/
theorem row_136789 : ordinaryPi (FullData.A.row (136789 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210127) := ⟨Elkies28.K28Q003.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136789 : Fin 149155) 210127
    Elkies28.K28Q003.datum193.translatedRoot Elkies28.K28Q003.datum194.translatedRoot Elkies28.K28Q003.datum195.translatedRoot
    Elkies28.K28Q003.datum193.exponent Elkies28.K28Q003.datum194.exponent Elkies28.K28Q003.datum195.exponent
    Elkies28.K28Q003.datum193.root Elkies28.K28Q003.datum194.root Elkies28.K28Q003.datum195.root
    18810 18811 18812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum193 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum193 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum194 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum194 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum195 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum195 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum195 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136789) =
      [(18810, 2), (18811, 2), (18812, 2)])

/-- Fully split scalar CSR row 136790, above 210143. -/
theorem row_136790 : ordinaryPi (FullData.A.row (136790 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210143) := ⟨Elkies28.K28Q003.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136790 : Fin 149155) 210143
    Elkies28.K28Q003.datum196.translatedRoot Elkies28.K28Q003.datum197.translatedRoot Elkies28.K28Q003.datum198.translatedRoot
    Elkies28.K28Q003.datum196.exponent Elkies28.K28Q003.datum197.exponent Elkies28.K28Q003.datum198.exponent
    Elkies28.K28Q003.datum196.root Elkies28.K28Q003.datum197.root Elkies28.K28Q003.datum198.root
    18813 18814 18815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum196 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum196 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum196 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum197 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum197 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum198 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum198 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136790) =
      [(18813, 2), (18814, 2), (18815, 2)])

/-- Fully split scalar CSR row 136791, above 210187. -/
theorem row_136791 : ordinaryPi (FullData.A.row (136791 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210187) := ⟨Elkies28.K28Q003.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136791 : Fin 149155) 210187
    Elkies28.K28Q003.datum201.translatedRoot Elkies28.K28Q003.datum202.translatedRoot Elkies28.K28Q003.datum203.translatedRoot
    Elkies28.K28Q003.datum201.exponent Elkies28.K28Q003.datum202.exponent Elkies28.K28Q003.datum203.exponent
    Elkies28.K28Q003.datum201.root Elkies28.K28Q003.datum202.root Elkies28.K28Q003.datum203.root
    18818 18819 18820
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum201 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum201 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum201 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum202 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum202 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum202 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum203 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum203 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum203 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18820, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136791) =
      [(18818, 2), (18819, 2), (18820, 2)])

/-- Fully split scalar CSR row 136792, above 210229. -/
theorem row_136792 : ordinaryPi (FullData.A.row (136792 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210229) := ⟨Elkies28.K28Q003.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136792 : Fin 149155) 210229
    Elkies28.K28Q003.datum205.translatedRoot Elkies28.K28Q003.datum206.translatedRoot Elkies28.K28Q003.datum207.translatedRoot
    Elkies28.K28Q003.datum205.exponent Elkies28.K28Q003.datum206.exponent Elkies28.K28Q003.datum207.exponent
    Elkies28.K28Q003.datum205.root Elkies28.K28Q003.datum206.root Elkies28.K28Q003.datum207.root
    18822 18823 18824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum205 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum205 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum205 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum206 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum206 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum206 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum207 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum207 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum207 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136792) =
      [(18822, 2), (18823, 2), (18824, 2)])

/-- Fully split scalar CSR row 136793, above 210467. -/
theorem row_136793 : ordinaryPi (FullData.A.row (136793 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210467) := ⟨Elkies28.K28Q003.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136793 : Fin 149155) 210467
    Elkies28.K28Q003.datum222.translatedRoot Elkies28.K28Q003.datum223.translatedRoot Elkies28.K28Q003.datum224.translatedRoot
    Elkies28.K28Q003.datum222.exponent Elkies28.K28Q003.datum223.exponent Elkies28.K28Q003.datum224.exponent
    Elkies28.K28Q003.datum222.root Elkies28.K28Q003.datum223.root Elkies28.K28Q003.datum224.root
    18839 18840 18841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum222 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum222 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum222 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum223 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum223 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum223 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum224 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum224 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum224 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136793) =
      [(18839, 2), (18840, 2), (18841, 2)])

/-- Fully split scalar CSR row 136794, above 210533. -/
theorem row_136794 : ordinaryPi (FullData.A.row (136794 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210533) := ⟨Elkies28.K28Q003.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136794 : Fin 149155) 210533
    Elkies28.K28Q003.datum228.translatedRoot Elkies28.K28Q003.datum229.translatedRoot Elkies28.K28Q003.datum230.translatedRoot
    Elkies28.K28Q003.datum228.exponent Elkies28.K28Q003.datum229.exponent Elkies28.K28Q003.datum230.exponent
    Elkies28.K28Q003.datum228.root Elkies28.K28Q003.datum229.root Elkies28.K28Q003.datum230.root
    18845 18846 18847
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum228 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum228 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum228 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum229 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum229 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum229 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum230 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum230 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum230 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18847, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136794) =
      [(18845, 2), (18846, 2), (18847, 2)])

/-- Fully split scalar CSR row 136795, above 210709. -/
theorem row_136795 : ordinaryPi (FullData.A.row (136795 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210709) := ⟨Elkies28.K28Q003.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136795 : Fin 149155) 210709
    Elkies28.K28Q003.datum236.translatedRoot Elkies28.K28Q003.datum237.translatedRoot Elkies28.K28Q003.datum238.translatedRoot
    Elkies28.K28Q003.datum236.exponent Elkies28.K28Q003.datum237.exponent Elkies28.K28Q003.datum238.exponent
    Elkies28.K28Q003.datum236.root Elkies28.K28Q003.datum237.root Elkies28.K28Q003.datum238.root
    18853 18854 18855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum236 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum236 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum236 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum237 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum237 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum237 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum238 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum238 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum238 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136795) =
      [(18853, 2), (18854, 2), (18855, 2)])

/-- Fully split scalar CSR row 136796, above 210719. -/
theorem row_136796 : ordinaryPi (FullData.A.row (136796 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210719) := ⟨Elkies28.K28Q003.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136796 : Fin 149155) 210719
    Elkies28.K28Q003.datum239.translatedRoot Elkies28.K28Q003.datum240.translatedRoot Elkies28.K28Q003.datum241.translatedRoot
    Elkies28.K28Q003.datum239.exponent Elkies28.K28Q003.datum240.exponent Elkies28.K28Q003.datum241.exponent
    Elkies28.K28Q003.datum239.root Elkies28.K28Q003.datum240.root Elkies28.K28Q003.datum241.root
    18856 18857 18858
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum239 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum239 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum239 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum240 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum240 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum240 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum241 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum241 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum241 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18858, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136796) =
      [(18856, 2), (18857, 2), (18858, 2)])

/-- Fully split scalar CSR row 136797, above 210761. -/
theorem row_136797 : ordinaryPi (FullData.A.row (136797 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210761) := ⟨Elkies28.K28Q003.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136797 : Fin 149155) 210761
    Elkies28.K28Q003.datum243.translatedRoot Elkies28.K28Q003.datum244.translatedRoot Elkies28.K28Q003.datum245.translatedRoot
    Elkies28.K28Q003.datum243.exponent Elkies28.K28Q003.datum244.exponent Elkies28.K28Q003.datum245.exponent
    Elkies28.K28Q003.datum243.root Elkies28.K28Q003.datum244.root Elkies28.K28Q003.datum245.root
    18860 18861 18862
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum243 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum243 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum243 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum244 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum244 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum244 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum245 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum245 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum245 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18862, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136797) =
      [(18860, 2), (18861, 2), (18862, 2)])

/-- Fully split scalar CSR row 136798, above 210773. -/
theorem row_136798 : ordinaryPi (FullData.A.row (136798 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210773) := ⟨Elkies28.K28Q003.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136798 : Fin 149155) 210773
    Elkies28.K28Q003.datum246.translatedRoot Elkies28.K28Q003.datum247.translatedRoot Elkies28.K28Q003.datum248.translatedRoot
    Elkies28.K28Q003.datum246.exponent Elkies28.K28Q003.datum247.exponent Elkies28.K28Q003.datum248.exponent
    Elkies28.K28Q003.datum246.root Elkies28.K28Q003.datum247.root Elkies28.K28Q003.datum248.root
    18863 18864 18865
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum246 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum246 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum246 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum247 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum247 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum247 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum248 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum248 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum248 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18865, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136798) =
      [(18863, 2), (18864, 2), (18865, 2)])

/-- Fully split scalar CSR row 136799, above 210857. -/
theorem row_136799 : ordinaryPi (FullData.A.row (136799 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210857) := ⟨Elkies28.K28Q003.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136799 : Fin 149155) 210857
    Elkies28.K28Q003.datum251.translatedRoot Elkies28.K28Q003.datum252.translatedRoot Elkies28.K28Q003.datum253.translatedRoot
    Elkies28.K28Q003.datum251.exponent Elkies28.K28Q003.datum252.exponent Elkies28.K28Q003.datum253.exponent
    Elkies28.K28Q003.datum251.root Elkies28.K28Q003.datum252.root Elkies28.K28Q003.datum253.root
    18868 18869 18870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum251 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum251 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum252 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum252 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum252 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum253 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum253 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum253 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136799) =
      [(18868, 2), (18869, 2), (18870, 2)])

/-- Fully split scalar CSR row 136800, above 210907. -/
theorem row_136800 : ordinaryPi (FullData.A.row (136800 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210907) := ⟨Elkies28.K28Q003.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136800 : Fin 149155) 210907
    Elkies28.K28Q003.datum256.translatedRoot Elkies28.K28Q003.datum257.translatedRoot Elkies28.K28Q003.datum258.translatedRoot
    Elkies28.K28Q003.datum256.exponent Elkies28.K28Q003.datum257.exponent Elkies28.K28Q003.datum258.exponent
    Elkies28.K28Q003.datum256.root Elkies28.K28Q003.datum257.root Elkies28.K28Q003.datum258.root
    18873 18874 18875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum256 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum256 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum256 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum257 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum257 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum257 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum258 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum258 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum258 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136800) =
      [(18873, 2), (18874, 2), (18875, 2)])

/-- Fully split scalar CSR row 136801, above 210913. -/
theorem row_136801 : ordinaryPi (FullData.A.row (136801 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210913) := ⟨Elkies28.K28Q003.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136801 : Fin 149155) 210913
    Elkies28.K28Q003.datum259.translatedRoot Elkies28.K28Q003.datum260.translatedRoot Elkies28.K28Q003.datum261.translatedRoot
    Elkies28.K28Q003.datum259.exponent Elkies28.K28Q003.datum260.exponent Elkies28.K28Q003.datum261.exponent
    Elkies28.K28Q003.datum259.root Elkies28.K28Q003.datum260.root Elkies28.K28Q003.datum261.root
    18876 18877 18878
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum259 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum259 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum259 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum260 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum260 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum260 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum261 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum261 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum261 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18878, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136801) =
      [(18876, 2), (18877, 2), (18878, 2)])

/-- Fully split scalar CSR row 136802, above 210943. -/
theorem row_136802 : ordinaryPi (FullData.A.row (136802 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 210943) := ⟨Elkies28.K28Q003.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136802 : Fin 149155) 210943
    Elkies28.K28Q003.datum263.translatedRoot Elkies28.K28Q003.datum264.translatedRoot Elkies28.K28Q003.datum265.translatedRoot
    Elkies28.K28Q003.datum263.exponent Elkies28.K28Q003.datum264.exponent Elkies28.K28Q003.datum265.exponent
    Elkies28.K28Q003.datum263.root Elkies28.K28Q003.datum264.root Elkies28.K28Q003.datum265.root
    18880 18881 18882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum263 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum263 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum263 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum264 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum264 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum265 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum265 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum265 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136802) =
      [(18880, 2), (18881, 2), (18882, 2)])

/-- Fully split scalar CSR row 136803, above 211007. -/
theorem row_136803 : ordinaryPi (FullData.A.row (136803 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 211007) := ⟨Elkies28.K28Q003.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136803 : Fin 149155) 211007
    Elkies28.K28Q003.datum266.translatedRoot Elkies28.K28Q003.datum267.translatedRoot Elkies28.K28Q003.datum268.translatedRoot
    Elkies28.K28Q003.datum266.exponent Elkies28.K28Q003.datum267.exponent Elkies28.K28Q003.datum268.exponent
    Elkies28.K28Q003.datum266.root Elkies28.K28Q003.datum267.root Elkies28.K28Q003.datum268.root
    18883 18884 18885
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum266 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum266 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum266 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum267 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum267 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum267 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum268 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum268 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum268 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18885, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136803) =
      [(18883, 2), (18884, 2), (18885, 2)])

/-- Fully split scalar CSR row 136804, above 211151. -/
theorem row_136804 : ordinaryPi (FullData.A.row (136804 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 211151) := ⟨Elkies28.K28Q003.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136804 : Fin 149155) 211151
    Elkies28.K28Q003.datum274.translatedRoot Elkies28.K28Q003.datum275.translatedRoot Elkies28.K28Q003.datum276.translatedRoot
    Elkies28.K28Q003.datum274.exponent Elkies28.K28Q003.datum275.exponent Elkies28.K28Q003.datum276.exponent
    Elkies28.K28Q003.datum274.root Elkies28.K28Q003.datum275.root Elkies28.K28Q003.datum276.root
    18891 18892 18893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum274 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum274 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum274 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum275 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum275 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum275 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum276 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum276 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum276 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136804) =
      [(18891, 2), (18892, 2), (18893, 2)])

/-- Fully split scalar CSR row 136805, above 211241. -/
theorem row_136805 : ordinaryPi (FullData.A.row (136805 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 211241) := ⟨Elkies28.K28Q003.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136805 : Fin 149155) 211241
    Elkies28.K28Q003.datum284.translatedRoot Elkies28.K28Q003.datum285.translatedRoot Elkies28.K28Q003.datum286.translatedRoot
    Elkies28.K28Q003.datum284.exponent Elkies28.K28Q003.datum285.exponent Elkies28.K28Q003.datum286.exponent
    Elkies28.K28Q003.datum284.root Elkies28.K28Q003.datum285.root Elkies28.K28Q003.datum286.root
    18901 18902 18903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum284 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum284 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum284 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum285 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum285 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum285 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum286 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum286 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum286 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136805) =
      [(18901, 2), (18902, 2), (18903, 2)])

/-- Fully split scalar CSR row 136806, above 211283. -/
theorem row_136806 : ordinaryPi (FullData.A.row (136806 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 211283) := ⟨Elkies28.K28Q003.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136806 : Fin 149155) 211283
    Elkies28.K28Q003.datum289.translatedRoot Elkies28.K28Q003.datum290.translatedRoot Elkies28.K28Q003.datum291.translatedRoot
    Elkies28.K28Q003.datum289.exponent Elkies28.K28Q003.datum290.exponent Elkies28.K28Q003.datum291.exponent
    Elkies28.K28Q003.datum289.root Elkies28.K28Q003.datum290.root Elkies28.K28Q003.datum291.root
    18906 18907 18908
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum289 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum289 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum289 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum290 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum290 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum290 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum291 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum291 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum291 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18908, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136806) =
      [(18906, 2), (18907, 2), (18908, 2)])

/-- Fully split scalar CSR row 136807, above 211333. -/
theorem row_136807 : ordinaryPi (FullData.A.row (136807 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 211333) := ⟨Elkies28.K28Q003.datum295.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136807 : Fin 149155) 211333
    Elkies28.K28Q003.datum295.translatedRoot Elkies28.K28Q003.datum296.translatedRoot Elkies28.K28Q003.datum297.translatedRoot
    Elkies28.K28Q003.datum295.exponent Elkies28.K28Q003.datum296.exponent Elkies28.K28Q003.datum297.exponent
    Elkies28.K28Q003.datum295.root Elkies28.K28Q003.datum296.root Elkies28.K28Q003.datum297.root
    18912 18913 18914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum295 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum295 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum295 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum296 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum296 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum296 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum297 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum297 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum297 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136807) =
      [(18912, 2), (18913, 2), (18914, 2)])

/-- Fully split scalar CSR row 136808, above 211433. -/
theorem row_136808 : ordinaryPi (FullData.A.row (136808 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 211433) := ⟨Elkies28.K28Q003.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136808 : Fin 149155) 211433
    Elkies28.K28Q003.datum301.translatedRoot Elkies28.K28Q003.datum302.translatedRoot Elkies28.K28Q003.datum303.translatedRoot
    Elkies28.K28Q003.datum301.exponent Elkies28.K28Q003.datum302.exponent Elkies28.K28Q003.datum303.exponent
    Elkies28.K28Q003.datum301.root Elkies28.K28Q003.datum302.root Elkies28.K28Q003.datum303.root
    18918 18919 18920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum301 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum301 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum301 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum302 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum302 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum302 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum303 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum303 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum303 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136808) =
      [(18918, 2), (18919, 2), (18920, 2)])

/-- Fully split scalar CSR row 136809, above 211501. -/
theorem row_136809 : ordinaryPi (FullData.A.row (136809 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 211501) := ⟨Elkies28.K28Q003.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136809 : Fin 149155) 211501
    Elkies28.K28Q003.datum306.translatedRoot Elkies28.K28Q003.datum307.translatedRoot Elkies28.K28Q003.datum308.translatedRoot
    Elkies28.K28Q003.datum306.exponent Elkies28.K28Q003.datum307.exponent Elkies28.K28Q003.datum308.exponent
    Elkies28.K28Q003.datum306.root Elkies28.K28Q003.datum307.root Elkies28.K28Q003.datum308.root
    18923 18924 18925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum306 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum306 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum307 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum307 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum307 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum308 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum308 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum308 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136809) =
      [(18923, 2), (18924, 2), (18925, 2)])

/-- Fully split scalar CSR row 136810, above 211559. -/
theorem row_136810 : ordinaryPi (FullData.A.row (136810 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 211559) := ⟨Elkies28.K28Q003.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136810 : Fin 149155) 211559
    Elkies28.K28Q003.datum310.translatedRoot Elkies28.K28Q003.datum311.translatedRoot Elkies28.K28Q003.datum312.translatedRoot
    Elkies28.K28Q003.datum310.exponent Elkies28.K28Q003.datum311.exponent Elkies28.K28Q003.datum312.exponent
    Elkies28.K28Q003.datum310.root Elkies28.K28Q003.datum311.root Elkies28.K28Q003.datum312.root
    18927 18928 18929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum310 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum310 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum310 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum311 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum311 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum311 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum312 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum312 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum312 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136810) =
      [(18927, 2), (18928, 2), (18929, 2)])

/-- Fully split scalar CSR row 136811, above 211639. -/
theorem row_136811 : ordinaryPi (FullData.A.row (136811 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 211639) := ⟨Elkies28.K28Q003.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136811 : Fin 149155) 211639
    Elkies28.K28Q003.datum314.translatedRoot Elkies28.K28Q003.datum315.translatedRoot Elkies28.K28Q003.datum316.translatedRoot
    Elkies28.K28Q003.datum314.exponent Elkies28.K28Q003.datum315.exponent Elkies28.K28Q003.datum316.exponent
    Elkies28.K28Q003.datum314.root Elkies28.K28Q003.datum315.root Elkies28.K28Q003.datum316.root
    18931 18932 18933
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum314 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum314 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum314 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum315 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum315 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum315 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum316 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum316 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum316 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18933, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136811) =
      [(18931, 2), (18932, 2), (18933, 2)])

/-- Fully split scalar CSR row 136812, above 211777. -/
theorem row_136812 : ordinaryPi (FullData.A.row (136812 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 211777) := ⟨Elkies28.K28Q003.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136812 : Fin 149155) 211777
    Elkies28.K28Q003.datum327.translatedRoot Elkies28.K28Q003.datum328.translatedRoot Elkies28.K28Q003.datum329.translatedRoot
    Elkies28.K28Q003.datum327.exponent Elkies28.K28Q003.datum328.exponent Elkies28.K28Q003.datum329.exponent
    Elkies28.K28Q003.datum327.root Elkies28.K28Q003.datum328.root Elkies28.K28Q003.datum329.root
    18944 18945 18946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum327 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum327 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum327 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum328 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum328 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum328 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum329 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum329 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum329 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136812) =
      [(18944, 2), (18945, 2), (18946, 2)])

/-- Fully split scalar CSR row 136813, above 211867. -/
theorem row_136813 : ordinaryPi (FullData.A.row (136813 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 211867) := ⟨Elkies28.K28Q003.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136813 : Fin 149155) 211867
    Elkies28.K28Q003.datum334.translatedRoot Elkies28.K28Q003.datum335.translatedRoot Elkies28.K28Q003.datum336.translatedRoot
    Elkies28.K28Q003.datum334.exponent Elkies28.K28Q003.datum335.exponent Elkies28.K28Q003.datum336.exponent
    Elkies28.K28Q003.datum334.root Elkies28.K28Q003.datum335.root Elkies28.K28Q003.datum336.root
    18951 18952 18953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum334 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum334 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum334 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum335 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum335 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum335 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum336 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum336 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum336 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136813) =
      [(18951, 2), (18952, 2), (18953, 2)])

/-- Fully split scalar CSR row 136814, above 211979. -/
theorem row_136814 : ordinaryPi (FullData.A.row (136814 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 211979) := ⟨Elkies28.K28Q003.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136814 : Fin 149155) 211979
    Elkies28.K28Q003.datum343.translatedRoot Elkies28.K28Q003.datum344.translatedRoot Elkies28.K28Q003.datum345.translatedRoot
    Elkies28.K28Q003.datum343.exponent Elkies28.K28Q003.datum344.exponent Elkies28.K28Q003.datum345.exponent
    Elkies28.K28Q003.datum343.root Elkies28.K28Q003.datum344.root Elkies28.K28Q003.datum345.root
    18960 18961 18962
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum343 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum343 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum343 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum344 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum344 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum345 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum345 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum345 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18962, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136814) =
      [(18960, 2), (18961, 2), (18962, 2)])

/-- Fully split scalar CSR row 136815, above 212039. -/
theorem row_136815 : ordinaryPi (FullData.A.row (136815 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 212039) := ⟨Elkies28.K28Q003.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136815 : Fin 149155) 212039
    Elkies28.K28Q003.datum348.translatedRoot Elkies28.K28Q003.datum349.translatedRoot Elkies28.K28Q003.datum350.translatedRoot
    Elkies28.K28Q003.datum348.exponent Elkies28.K28Q003.datum349.exponent Elkies28.K28Q003.datum350.exponent
    Elkies28.K28Q003.datum348.root Elkies28.K28Q003.datum349.root Elkies28.K28Q003.datum350.root
    18965 18966 18967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum348 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum348 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum348 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum349 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum349 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum349 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum350 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum350 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum350 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136815) =
      [(18965, 2), (18966, 2), (18967, 2)])

/-- Fully split scalar CSR row 136816, above 212117. -/
theorem row_136816 : ordinaryPi (FullData.A.row (136816 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 212117) := ⟨Elkies28.K28Q003.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136816 : Fin 149155) 212117
    Elkies28.K28Q003.datum354.translatedRoot Elkies28.K28Q003.datum355.translatedRoot Elkies28.K28Q003.datum356.translatedRoot
    Elkies28.K28Q003.datum354.exponent Elkies28.K28Q003.datum355.exponent Elkies28.K28Q003.datum356.exponent
    Elkies28.K28Q003.datum354.root Elkies28.K28Q003.datum355.root Elkies28.K28Q003.datum356.root
    18971 18972 18973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum354 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum354 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum354 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum355 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum355 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum355 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum356 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum356 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum356 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136816) =
      [(18971, 2), (18972, 2), (18973, 2)])

/-- Fully split scalar CSR row 136817, above 212183. -/
theorem row_136817 : ordinaryPi (FullData.A.row (136817 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 212183) := ⟨Elkies28.K28Q003.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136817 : Fin 149155) 212183
    Elkies28.K28Q003.datum360.translatedRoot Elkies28.K28Q003.datum361.translatedRoot Elkies28.K28Q003.datum362.translatedRoot
    Elkies28.K28Q003.datum360.exponent Elkies28.K28Q003.datum361.exponent Elkies28.K28Q003.datum362.exponent
    Elkies28.K28Q003.datum360.root Elkies28.K28Q003.datum361.root Elkies28.K28Q003.datum362.root
    18977 18978 18979
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum360 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum360 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum360 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum361 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum361 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum361 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum362 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum362 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum362 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18979, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136817) =
      [(18977, 2), (18978, 2), (18979, 2)])

/-- Fully split scalar CSR row 136818, above 212207. -/
theorem row_136818 : ordinaryPi (FullData.A.row (136818 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 212207) := ⟨Elkies28.K28Q003.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136818 : Fin 149155) 212207
    Elkies28.K28Q003.datum363.translatedRoot Elkies28.K28Q003.datum364.translatedRoot Elkies28.K28Q003.datum365.translatedRoot
    Elkies28.K28Q003.datum363.exponent Elkies28.K28Q003.datum364.exponent Elkies28.K28Q003.datum365.exponent
    Elkies28.K28Q003.datum363.root Elkies28.K28Q003.datum364.root Elkies28.K28Q003.datum365.root
    18980 18981 18982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum363 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum363 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum363 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum364 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum364 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum364 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum365 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum365 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum365 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136818) =
      [(18980, 2), (18981, 2), (18982, 2)])

/-- Fully split scalar CSR row 136819, above 212227. -/
theorem row_136819 : ordinaryPi (FullData.A.row (136819 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 212227) := ⟨Elkies28.K28Q003.datum367.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136819 : Fin 149155) 212227
    Elkies28.K28Q003.datum367.translatedRoot Elkies28.K28Q003.datum368.translatedRoot Elkies28.K28Q003.datum369.translatedRoot
    Elkies28.K28Q003.datum367.exponent Elkies28.K28Q003.datum368.exponent Elkies28.K28Q003.datum369.exponent
    Elkies28.K28Q003.datum367.root Elkies28.K28Q003.datum368.root Elkies28.K28Q003.datum369.root
    18984 18985 18986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum367 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum367 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum367 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum368 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum368 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum368 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum369 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum369 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum369 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136819) =
      [(18984, 2), (18985, 2), (18986, 2)])

/-- Fully split scalar CSR row 136820, above 212383. -/
theorem row_136820 : ordinaryPi (FullData.A.row (136820 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 212383) := ⟨Elkies28.K28Q003.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136820 : Fin 149155) 212383
    Elkies28.K28Q003.datum374.translatedRoot Elkies28.K28Q003.datum375.translatedRoot Elkies28.K28Q003.datum376.translatedRoot
    Elkies28.K28Q003.datum374.exponent Elkies28.K28Q003.datum375.exponent Elkies28.K28Q003.datum376.exponent
    Elkies28.K28Q003.datum374.root Elkies28.K28Q003.datum375.root Elkies28.K28Q003.datum376.root
    18991 18992 18993
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum374 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum374 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum374 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum375 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum375 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum375 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum376 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum376 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum376 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18993, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136820) =
      [(18991, 2), (18992, 2), (18993, 2)])

/-- Fully split scalar CSR row 136821, above 212423. -/
theorem row_136821 : ordinaryPi (FullData.A.row (136821 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 212423) := ⟨Elkies28.K28Q003.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136821 : Fin 149155) 212423
    Elkies28.K28Q003.datum379.translatedRoot Elkies28.K28Q003.datum380.translatedRoot Elkies28.K28Q003.datum381.translatedRoot
    Elkies28.K28Q003.datum379.exponent Elkies28.K28Q003.datum380.exponent Elkies28.K28Q003.datum381.exponent
    Elkies28.K28Q003.datum379.root Elkies28.K28Q003.datum380.root Elkies28.K28Q003.datum381.root
    18996 18997 18998
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum379 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum379 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum379 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum380 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum380 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum380 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum381 ∈ Elkies28.K28C094.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum381 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum381 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨18998, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136821) =
      [(18996, 2), (18997, 2), (18998, 2)])

/-- Fully split scalar CSR row 136822, above 212507. -/
theorem row_136822 : ordinaryPi (FullData.A.row (136822 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 212507) := ⟨Elkies28.K28Q003.datum385.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136822 : Fin 149155) 212507
    Elkies28.K28Q003.datum385.translatedRoot Elkies28.K28Q003.datum386.translatedRoot Elkies28.K28Q003.datum387.translatedRoot
    Elkies28.K28Q003.datum385.exponent Elkies28.K28Q003.datum386.exponent Elkies28.K28Q003.datum387.exponent
    Elkies28.K28Q003.datum385.root Elkies28.K28Q003.datum386.root Elkies28.K28Q003.datum387.root
    19002 19003 19004
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum385 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum385 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum385 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum386 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum386 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum386 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum387 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum387 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum387 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19004, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136822) =
      [(19002, 2), (19003, 2), (19004, 2)])

/-- Fully split scalar CSR row 136823, above 212561. -/
theorem row_136823 : ordinaryPi (FullData.A.row (136823 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 212561) := ⟨Elkies28.K28Q003.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136823 : Fin 149155) 212561
    Elkies28.K28Q003.datum389.translatedRoot Elkies28.K28Q003.datum390.translatedRoot Elkies28.K28Q003.datum391.translatedRoot
    Elkies28.K28Q003.datum389.exponent Elkies28.K28Q003.datum390.exponent Elkies28.K28Q003.datum391.exponent
    Elkies28.K28Q003.datum389.root Elkies28.K28Q003.datum390.root Elkies28.K28Q003.datum391.root
    19006 19007 19008
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum389 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum389 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum389 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum390 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum390 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum390 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum391 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum391 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum391 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19008, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136823) =
      [(19006, 2), (19007, 2), (19008, 2)])

/-- Fully split scalar CSR row 136824, above 212587. -/
theorem row_136824 : ordinaryPi (FullData.A.row (136824 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 212587) := ⟨Elkies28.K28Q003.datum392.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136824 : Fin 149155) 212587
    Elkies28.K28Q003.datum392.translatedRoot Elkies28.K28Q003.datum393.translatedRoot Elkies28.K28Q003.datum394.translatedRoot
    Elkies28.K28Q003.datum392.exponent Elkies28.K28Q003.datum393.exponent Elkies28.K28Q003.datum394.exponent
    Elkies28.K28Q003.datum392.root Elkies28.K28Q003.datum393.root Elkies28.K28Q003.datum394.root
    19009 19010 19011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum392 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum392 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum392 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum393 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum393 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum393 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum394 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum394 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum394 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q003.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136824) =
      [(19009, 2), (19010, 2), (19011, 2)])

/-- Fully split scalar CSR row 136825, above 212671. -/
theorem row_136825 : ordinaryPi (FullData.A.row (136825 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 212671) := ⟨Elkies28.K28Q004.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136825 : Fin 149155) 212671
    Elkies28.K28Q004.datum000.translatedRoot Elkies28.K28Q004.datum001.translatedRoot Elkies28.K28Q004.datum002.translatedRoot
    Elkies28.K28Q004.datum000.exponent Elkies28.K28Q004.datum001.exponent Elkies28.K28Q004.datum002.exponent
    Elkies28.K28Q004.datum000.root Elkies28.K28Q004.datum001.root Elkies28.K28Q004.datum002.root
    19017 19018 19019
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum000 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum000 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum001 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum001 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum002 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum002 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum002 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19019, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136825) =
      [(19017, 2), (19018, 2), (19019, 2)])

/-- Fully split scalar CSR row 136826, above 212677. -/
theorem row_136826 : ordinaryPi (FullData.A.row (136826 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 212677) := ⟨Elkies28.K28Q004.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136826 : Fin 149155) 212677
    Elkies28.K28Q004.datum003.translatedRoot Elkies28.K28Q004.datum004.translatedRoot Elkies28.K28Q004.datum005.translatedRoot
    Elkies28.K28Q004.datum003.exponent Elkies28.K28Q004.datum004.exponent Elkies28.K28Q004.datum005.exponent
    Elkies28.K28Q004.datum003.root Elkies28.K28Q004.datum004.root Elkies28.K28Q004.datum005.root
    19020 19021 19022
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum003 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum003 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum003 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum004 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum004 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum005 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum005 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19022, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136826) =
      [(19020, 2), (19021, 2), (19022, 2)])

/-- Fully split scalar CSR row 136827, above 212881. -/
theorem row_136827 : ordinaryPi (FullData.A.row (136827 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 212881) := ⟨Elkies28.K28Q004.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136827 : Fin 149155) 212881
    Elkies28.K28Q004.datum013.translatedRoot Elkies28.K28Q004.datum014.translatedRoot Elkies28.K28Q004.datum015.translatedRoot
    Elkies28.K28Q004.datum013.exponent Elkies28.K28Q004.datum014.exponent Elkies28.K28Q004.datum015.exponent
    Elkies28.K28Q004.datum013.root Elkies28.K28Q004.datum014.root Elkies28.K28Q004.datum015.root
    19030 19031 19032
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum013 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum013 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum014 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum014 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum015 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum015 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19032, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136827) =
      [(19030, 2), (19031, 2), (19032, 2)])

/-- Fully split scalar CSR row 136828, above 213043. -/
theorem row_136828 : ordinaryPi (FullData.A.row (136828 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 213043) := ⟨Elkies28.K28Q004.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136828 : Fin 149155) 213043
    Elkies28.K28Q004.datum021.translatedRoot Elkies28.K28Q004.datum022.translatedRoot Elkies28.K28Q004.datum023.translatedRoot
    Elkies28.K28Q004.datum021.exponent Elkies28.K28Q004.datum022.exponent Elkies28.K28Q004.datum023.exponent
    Elkies28.K28Q004.datum021.root Elkies28.K28Q004.datum022.root Elkies28.K28Q004.datum023.root
    19038 19039 19040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum021 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum021 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum022 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum022 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum022 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum023 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum023 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum023 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136828) =
      [(19038, 2), (19039, 2), (19040, 2)])

/-- Fully split scalar CSR row 136829, above 213067. -/
theorem row_136829 : ordinaryPi (FullData.A.row (136829 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 213067) := ⟨Elkies28.K28Q004.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136829 : Fin 149155) 213067
    Elkies28.K28Q004.datum024.translatedRoot Elkies28.K28Q004.datum025.translatedRoot Elkies28.K28Q004.datum026.translatedRoot
    Elkies28.K28Q004.datum024.exponent Elkies28.K28Q004.datum025.exponent Elkies28.K28Q004.datum026.exponent
    Elkies28.K28Q004.datum024.root Elkies28.K28Q004.datum025.root Elkies28.K28Q004.datum026.root
    19041 19042 19043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum024 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum024 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum024 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum025 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum025 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum026 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum026 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136829) =
      [(19041, 2), (19042, 2), (19043, 2)])

/-- Fully split scalar CSR row 136830, above 213253. -/
theorem row_136830 : ordinaryPi (FullData.A.row (136830 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 213253) := ⟨Elkies28.K28Q004.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136830 : Fin 149155) 213253
    Elkies28.K28Q004.datum039.translatedRoot Elkies28.K28Q004.datum040.translatedRoot Elkies28.K28Q004.datum041.translatedRoot
    Elkies28.K28Q004.datum039.exponent Elkies28.K28Q004.datum040.exponent Elkies28.K28Q004.datum041.exponent
    Elkies28.K28Q004.datum039.root Elkies28.K28Q004.datum040.root Elkies28.K28Q004.datum041.root
    19056 19057 19058
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum039 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum039 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum039 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum040 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum040 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum041 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum041 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19058, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136830) =
      [(19056, 2), (19057, 2), (19058, 2)])

/-- Fully split scalar CSR row 136831, above 213361. -/
theorem row_136831 : ordinaryPi (FullData.A.row (136831 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 213361) := ⟨Elkies28.K28Q004.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136831 : Fin 149155) 213361
    Elkies28.K28Q004.datum048.translatedRoot Elkies28.K28Q004.datum049.translatedRoot Elkies28.K28Q004.datum050.translatedRoot
    Elkies28.K28Q004.datum048.exponent Elkies28.K28Q004.datum049.exponent Elkies28.K28Q004.datum050.exponent
    Elkies28.K28Q004.datum048.root Elkies28.K28Q004.datum049.root Elkies28.K28Q004.datum050.root
    19065 19066 19067
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum048 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum048 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum049 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum049 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum050 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum050 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19067, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136831) =
      [(19065, 2), (19066, 2), (19067, 2)])

/-- Fully split scalar CSR row 136832, above 213649. -/
theorem row_136832 : ordinaryPi (FullData.A.row (136832 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 213649) := ⟨Elkies28.K28Q004.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136832 : Fin 149155) 213649
    Elkies28.K28Q004.datum068.translatedRoot Elkies28.K28Q004.datum069.translatedRoot Elkies28.K28Q004.datum070.translatedRoot
    Elkies28.K28Q004.datum068.exponent Elkies28.K28Q004.datum069.exponent Elkies28.K28Q004.datum070.exponent
    Elkies28.K28Q004.datum068.root Elkies28.K28Q004.datum069.root Elkies28.K28Q004.datum070.root
    19085 19086 19087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum068 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum068 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum069 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum069 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum070 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum070 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136832) =
      [(19085, 2), (19086, 2), (19087, 2)])

/-- Fully split scalar CSR row 136833, above 213737. -/
theorem row_136833 : ordinaryPi (FullData.A.row (136833 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 213737) := ⟨Elkies28.K28Q004.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136833 : Fin 149155) 213737
    Elkies28.K28Q004.datum073.translatedRoot Elkies28.K28Q004.datum074.translatedRoot Elkies28.K28Q004.datum075.translatedRoot
    Elkies28.K28Q004.datum073.exponent Elkies28.K28Q004.datum074.exponent Elkies28.K28Q004.datum075.exponent
    Elkies28.K28Q004.datum073.root Elkies28.K28Q004.datum074.root Elkies28.K28Q004.datum075.root
    19090 19091 19092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum073 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum073 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum073 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum074 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum074 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum075 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum075 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136833) =
      [(19090, 2), (19091, 2), (19092, 2)])

/-- Fully split scalar CSR row 136834, above 213751. -/
theorem row_136834 : ordinaryPi (FullData.A.row (136834 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 213751) := ⟨Elkies28.K28Q004.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136834 : Fin 149155) 213751
    Elkies28.K28Q004.datum076.translatedRoot Elkies28.K28Q004.datum077.translatedRoot Elkies28.K28Q004.datum078.translatedRoot
    Elkies28.K28Q004.datum076.exponent Elkies28.K28Q004.datum077.exponent Elkies28.K28Q004.datum078.exponent
    Elkies28.K28Q004.datum076.root Elkies28.K28Q004.datum077.root Elkies28.K28Q004.datum078.root
    19093 19094 19095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum076 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum076 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum077 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum077 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum077 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum078 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum078 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum078 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136834) =
      [(19093, 2), (19094, 2), (19095, 2)])

/-- Fully split scalar CSR row 136835, above 213881. -/
theorem row_136835 : ordinaryPi (FullData.A.row (136835 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 213881) := ⟨Elkies28.K28Q004.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136835 : Fin 149155) 213881
    Elkies28.K28Q004.datum084.translatedRoot Elkies28.K28Q004.datum085.translatedRoot Elkies28.K28Q004.datum086.translatedRoot
    Elkies28.K28Q004.datum084.exponent Elkies28.K28Q004.datum085.exponent Elkies28.K28Q004.datum086.exponent
    Elkies28.K28Q004.datum084.root Elkies28.K28Q004.datum085.root Elkies28.K28Q004.datum086.root
    19101 19102 19103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum084 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum084 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum085 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum085 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum085 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum086 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum086 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136835) =
      [(19101, 2), (19102, 2), (19103, 2)])

/-- Fully split scalar CSR row 136836, above 213953. -/
theorem row_136836 : ordinaryPi (FullData.A.row (136836 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 213953) := ⟨Elkies28.K28Q004.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136836 : Fin 149155) 213953
    Elkies28.K28Q004.datum092.translatedRoot Elkies28.K28Q004.datum093.translatedRoot Elkies28.K28Q004.datum094.translatedRoot
    Elkies28.K28Q004.datum092.exponent Elkies28.K28Q004.datum093.exponent Elkies28.K28Q004.datum094.exponent
    Elkies28.K28Q004.datum092.root Elkies28.K28Q004.datum093.root Elkies28.K28Q004.datum094.root
    19109 19110 19111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum092 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum092 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum093 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum093 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum094 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum094 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136836) =
      [(19109, 2), (19110, 2), (19111, 2)])

/-- Fully split scalar CSR row 136837, above 214003. -/
theorem row_136837 : ordinaryPi (FullData.A.row (136837 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214003) := ⟨Elkies28.K28Q004.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136837 : Fin 149155) 214003
    Elkies28.K28Q004.datum097.translatedRoot Elkies28.K28Q004.datum098.translatedRoot Elkies28.K28Q004.datum099.translatedRoot
    Elkies28.K28Q004.datum097.exponent Elkies28.K28Q004.datum098.exponent Elkies28.K28Q004.datum099.exponent
    Elkies28.K28Q004.datum097.root Elkies28.K28Q004.datum098.root Elkies28.K28Q004.datum099.root
    19114 19115 19116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum097 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum097 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum098 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum098 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum099 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum099 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136837) =
      [(19114, 2), (19115, 2), (19116, 2)])

/-- Fully split scalar CSR row 136838, above 214031. -/
theorem row_136838 : ordinaryPi (FullData.A.row (136838 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214031) := ⟨Elkies28.K28Q004.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136838 : Fin 149155) 214031
    Elkies28.K28Q004.datum102.translatedRoot Elkies28.K28Q004.datum103.translatedRoot Elkies28.K28Q004.datum104.translatedRoot
    Elkies28.K28Q004.datum102.exponent Elkies28.K28Q004.datum103.exponent Elkies28.K28Q004.datum104.exponent
    Elkies28.K28Q004.datum102.root Elkies28.K28Q004.datum103.root Elkies28.K28Q004.datum104.root
    19119 19120 19121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum102 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum102 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum103 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum103 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum104 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum104 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136838) =
      [(19119, 2), (19120, 2), (19121, 2)])

/-- Fully split scalar CSR row 136839, above 214043. -/
theorem row_136839 : ordinaryPi (FullData.A.row (136839 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214043) := ⟨Elkies28.K28Q004.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136839 : Fin 149155) 214043
    Elkies28.K28Q004.datum105.translatedRoot Elkies28.K28Q004.datum106.translatedRoot Elkies28.K28Q004.datum107.translatedRoot
    Elkies28.K28Q004.datum105.exponent Elkies28.K28Q004.datum106.exponent Elkies28.K28Q004.datum107.exponent
    Elkies28.K28Q004.datum105.root Elkies28.K28Q004.datum106.root Elkies28.K28Q004.datum107.root
    19122 19123 19124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum105 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum105 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum106 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum106 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum107 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum107 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136839) =
      [(19122, 2), (19123, 2), (19124, 2)])

/-- Fully split scalar CSR row 136840, above 214051. -/
theorem row_136840 : ordinaryPi (FullData.A.row (136840 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214051) := ⟨Elkies28.K28Q004.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136840 : Fin 149155) 214051
    Elkies28.K28Q004.datum108.translatedRoot Elkies28.K28Q004.datum109.translatedRoot Elkies28.K28Q004.datum110.translatedRoot
    Elkies28.K28Q004.datum108.exponent Elkies28.K28Q004.datum109.exponent Elkies28.K28Q004.datum110.exponent
    Elkies28.K28Q004.datum108.root Elkies28.K28Q004.datum109.root Elkies28.K28Q004.datum110.root
    19125 19126 19127
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum108 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum108 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum109 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum109 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum110 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum110 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19127, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136840) =
      [(19125, 2), (19126, 2), (19127, 2)])

/-- Fully split scalar CSR row 136841, above 214063. -/
theorem row_136841 : ordinaryPi (FullData.A.row (136841 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214063) := ⟨Elkies28.K28Q004.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136841 : Fin 149155) 214063
    Elkies28.K28Q004.datum111.translatedRoot Elkies28.K28Q004.datum112.translatedRoot Elkies28.K28Q004.datum113.translatedRoot
    Elkies28.K28Q004.datum111.exponent Elkies28.K28Q004.datum112.exponent Elkies28.K28Q004.datum113.exponent
    Elkies28.K28Q004.datum111.root Elkies28.K28Q004.datum112.root Elkies28.K28Q004.datum113.root
    19128 19129 19130
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum111 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum111 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum112 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum112 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum113 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum113 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19130, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136841) =
      [(19128, 2), (19129, 2), (19130, 2)])

/-- Fully split scalar CSR row 136842, above 214163. -/
theorem row_136842 : ordinaryPi (FullData.A.row (136842 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214163) := ⟨Elkies28.K28Q004.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136842 : Fin 149155) 214163
    Elkies28.K28Q004.datum116.translatedRoot Elkies28.K28Q004.datum117.translatedRoot Elkies28.K28Q004.datum118.translatedRoot
    Elkies28.K28Q004.datum116.exponent Elkies28.K28Q004.datum117.exponent Elkies28.K28Q004.datum118.exponent
    Elkies28.K28Q004.datum116.root Elkies28.K28Q004.datum117.root Elkies28.K28Q004.datum118.root
    19133 19134 19135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum116 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum116 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum117 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum117 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum118 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum118 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136842) =
      [(19133, 2), (19134, 2), (19135, 2)])

/-- Fully split scalar CSR row 136843, above 214211. -/
theorem row_136843 : ordinaryPi (FullData.A.row (136843 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214211) := ⟨Elkies28.K28Q004.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136843 : Fin 149155) 214211
    Elkies28.K28Q004.datum121.translatedRoot Elkies28.K28Q004.datum122.translatedRoot Elkies28.K28Q004.datum123.translatedRoot
    Elkies28.K28Q004.datum121.exponent Elkies28.K28Q004.datum122.exponent Elkies28.K28Q004.datum123.exponent
    Elkies28.K28Q004.datum121.root Elkies28.K28Q004.datum122.root Elkies28.K28Q004.datum123.root
    19138 19139 19140
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum121 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum121 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum121 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum122 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum122 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum122 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum123 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum123 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum123 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19140, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136843) =
      [(19138, 2), (19139, 2), (19140, 2)])

/-- Fully split scalar CSR row 136844, above 214213. -/
theorem row_136844 : ordinaryPi (FullData.A.row (136844 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214213) := ⟨Elkies28.K28Q004.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136844 : Fin 149155) 214213
    Elkies28.K28Q004.datum124.translatedRoot Elkies28.K28Q004.datum125.translatedRoot Elkies28.K28Q004.datum126.translatedRoot
    Elkies28.K28Q004.datum124.exponent Elkies28.K28Q004.datum125.exponent Elkies28.K28Q004.datum126.exponent
    Elkies28.K28Q004.datum124.root Elkies28.K28Q004.datum125.root Elkies28.K28Q004.datum126.root
    19141 19142 19143
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum124 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum124 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum125 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum125 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum126 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum126 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19143, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136844) =
      [(19141, 2), (19142, 2), (19143, 2)])

/-- Fully split scalar CSR row 136845, above 214243. -/
theorem row_136845 : ordinaryPi (FullData.A.row (136845 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 214243) := ⟨Elkies28.K28Q004.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136845 : Fin 149155) 214243
    Elkies28.K28Q004.datum128.translatedRoot Elkies28.K28Q004.datum129.translatedRoot Elkies28.K28Q004.datum130.translatedRoot
    Elkies28.K28Q004.datum128.exponent Elkies28.K28Q004.datum129.exponent Elkies28.K28Q004.datum130.exponent
    Elkies28.K28Q004.datum128.root Elkies28.K28Q004.datum129.root Elkies28.K28Q004.datum130.root
    19145 19146 19147
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum128 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum128 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum128 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum129 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum129 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum130 ∈ Elkies28.K28C095.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum130 ∈ Elkies28.K28T00N011.rawData := by
        rw [Elkies28.K28T00N011.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19147, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136845) =
      [(19145, 2), (19146, 2), (19147, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
