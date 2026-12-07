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
/-- Fully split scalar CSR row 138746, above 358867. -/
theorem row_138746 : ordinaryPi (FullData.A.row (138746 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358867) := ⟨Elkies28.K28Q033.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138746 : Fin 149155) 358867
    Elkies28.K28Q033.datum015.translatedRoot Elkies28.K28Q033.datum016.translatedRoot Elkies28.K28Q033.datum017.translatedRoot
    Elkies28.K28Q033.datum015.exponent Elkies28.K28Q033.datum016.exponent Elkies28.K28Q033.datum017.exponent
    Elkies28.K28Q033.datum015.root Elkies28.K28Q033.datum016.root Elkies28.K28Q033.datum017.root
    30632 30633 30634
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum015 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum015 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum016 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum016 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum016 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum017 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum017 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum017 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30634, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138746) =
      [(30632, 2), (30633, 2), (30634, 2)])

/-- Fully split scalar CSR row 138747, above 358903. -/
theorem row_138747 : ordinaryPi (FullData.A.row (138747 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358903) := ⟨Elkies28.K28Q033.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138747 : Fin 149155) 358903
    Elkies28.K28Q033.datum020.translatedRoot Elkies28.K28Q033.datum021.translatedRoot Elkies28.K28Q033.datum022.translatedRoot
    Elkies28.K28Q033.datum020.exponent Elkies28.K28Q033.datum021.exponent Elkies28.K28Q033.datum022.exponent
    Elkies28.K28Q033.datum020.root Elkies28.K28Q033.datum021.root Elkies28.K28Q033.datum022.root
    30637 30638 30639
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum020 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum020 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum021 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum021 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum022 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum022 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum022 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30639, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138747) =
      [(30637, 2), (30638, 2), (30639, 2)])

/-- Fully split scalar CSR row 138748, above 358931. -/
theorem row_138748 : ordinaryPi (FullData.A.row (138748 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358931) := ⟨Elkies28.K28Q033.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138748 : Fin 149155) 358931
    Elkies28.K28Q033.datum025.translatedRoot Elkies28.K28Q033.datum026.translatedRoot Elkies28.K28Q033.datum027.translatedRoot
    Elkies28.K28Q033.datum025.exponent Elkies28.K28Q033.datum026.exponent Elkies28.K28Q033.datum027.exponent
    Elkies28.K28Q033.datum025.root Elkies28.K28Q033.datum026.root Elkies28.K28Q033.datum027.root
    30642 30643 30644
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum025 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum025 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum026 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum026 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum026 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum027 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum027 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum027 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30644, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138748) =
      [(30642, 2), (30643, 2), (30644, 2)])

/-- Fully split scalar CSR row 138749, above 358973. -/
theorem row_138749 : ordinaryPi (FullData.A.row (138749 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358973) := ⟨Elkies28.K28Q033.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138749 : Fin 149155) 358973
    Elkies28.K28Q033.datum029.translatedRoot Elkies28.K28Q033.datum030.translatedRoot Elkies28.K28Q033.datum031.translatedRoot
    Elkies28.K28Q033.datum029.exponent Elkies28.K28Q033.datum030.exponent Elkies28.K28Q033.datum031.exponent
    Elkies28.K28Q033.datum029.root Elkies28.K28Q033.datum030.root Elkies28.K28Q033.datum031.root
    30646 30647 30648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum029 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum029 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum029 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum030 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum030 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum030 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum031 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum031 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum031 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138749) =
      [(30646, 2), (30647, 2), (30648, 2)])

/-- Fully split scalar CSR row 138750, above 359209. -/
theorem row_138750 : ordinaryPi (FullData.A.row (138750 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 359209) := ⟨Elkies28.K28Q033.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138750 : Fin 149155) 359209
    Elkies28.K28Q033.datum042.translatedRoot Elkies28.K28Q033.datum043.translatedRoot Elkies28.K28Q033.datum044.translatedRoot
    Elkies28.K28Q033.datum042.exponent Elkies28.K28Q033.datum043.exponent Elkies28.K28Q033.datum044.exponent
    Elkies28.K28Q033.datum042.root Elkies28.K28Q033.datum043.root Elkies28.K28Q033.datum044.root
    30659 30660 30661
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum042 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum042 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum042 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum043 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum043 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum044 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum044 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum044 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30661, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138750) =
      [(30659, 2), (30660, 2), (30661, 2)])

/-- Fully split scalar CSR row 138751, above 359279. -/
theorem row_138751 : ordinaryPi (FullData.A.row (138751 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 359279) := ⟨Elkies28.K28Q033.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138751 : Fin 149155) 359279
    Elkies28.K28Q033.datum048.translatedRoot Elkies28.K28Q033.datum049.translatedRoot Elkies28.K28Q033.datum050.translatedRoot
    Elkies28.K28Q033.datum048.exponent Elkies28.K28Q033.datum049.exponent Elkies28.K28Q033.datum050.exponent
    Elkies28.K28Q033.datum048.root Elkies28.K28Q033.datum049.root Elkies28.K28Q033.datum050.root
    30665 30666 30667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum048 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum048 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum049 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum049 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum049 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum050 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum050 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum050 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138751) =
      [(30665, 2), (30666, 2), (30667, 2)])

/-- Fully split scalar CSR row 138752, above 359323. -/
theorem row_138752 : ordinaryPi (FullData.A.row (138752 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 359323) := ⟨Elkies28.K28Q033.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138752 : Fin 149155) 359323
    Elkies28.K28Q033.datum054.translatedRoot Elkies28.K28Q033.datum055.translatedRoot Elkies28.K28Q033.datum056.translatedRoot
    Elkies28.K28Q033.datum054.exponent Elkies28.K28Q033.datum055.exponent Elkies28.K28Q033.datum056.exponent
    Elkies28.K28Q033.datum054.root Elkies28.K28Q033.datum055.root Elkies28.K28Q033.datum056.root
    30671 30672 30673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum054 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum054 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum055 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum055 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum056 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum056 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138752) =
      [(30671, 2), (30672, 2), (30673, 2)])

/-- Fully split scalar CSR row 138753, above 359389. -/
theorem row_138753 : ordinaryPi (FullData.A.row (138753 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 359389) := ⟨Elkies28.K28Q033.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138753 : Fin 149155) 359389
    Elkies28.K28Q033.datum059.translatedRoot Elkies28.K28Q033.datum060.translatedRoot Elkies28.K28Q033.datum061.translatedRoot
    Elkies28.K28Q033.datum059.exponent Elkies28.K28Q033.datum060.exponent Elkies28.K28Q033.datum061.exponent
    Elkies28.K28Q033.datum059.root Elkies28.K28Q033.datum060.root Elkies28.K28Q033.datum061.root
    30676 30677 30678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum059 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum059 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum060 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum060 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum060 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum061 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum061 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138753) =
      [(30676, 2), (30677, 2), (30678, 2)])

/-- Fully split scalar CSR row 138754, above 359417. -/
theorem row_138754 : ordinaryPi (FullData.A.row (138754 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 359417) := ⟨Elkies28.K28Q033.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138754 : Fin 149155) 359417
    Elkies28.K28Q033.datum063.translatedRoot Elkies28.K28Q033.datum064.translatedRoot Elkies28.K28Q033.datum065.translatedRoot
    Elkies28.K28Q033.datum063.exponent Elkies28.K28Q033.datum064.exponent Elkies28.K28Q033.datum065.exponent
    Elkies28.K28Q033.datum063.root Elkies28.K28Q033.datum064.root Elkies28.K28Q033.datum065.root
    30680 30681 30682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum063 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum063 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum064 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum064 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum065 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum065 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138754) =
      [(30680, 2), (30681, 2), (30682, 2)])

/-- Fully split scalar CSR row 138755, above 359563. -/
theorem row_138755 : ordinaryPi (FullData.A.row (138755 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 359563) := ⟨Elkies28.K28Q033.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138755 : Fin 149155) 359563
    Elkies28.K28Q033.datum073.translatedRoot Elkies28.K28Q033.datum074.translatedRoot Elkies28.K28Q033.datum075.translatedRoot
    Elkies28.K28Q033.datum073.exponent Elkies28.K28Q033.datum074.exponent Elkies28.K28Q033.datum075.exponent
    Elkies28.K28Q033.datum073.root Elkies28.K28Q033.datum074.root Elkies28.K28Q033.datum075.root
    30690 30691 30692
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum073 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum073 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum073 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum074 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum074 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum074 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum075 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum075 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum075 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30692, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138755) =
      [(30690, 2), (30691, 2), (30692, 2)])

/-- Fully split scalar CSR row 138756, above 359747. -/
theorem row_138756 : ordinaryPi (FullData.A.row (138756 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 359747) := ⟨Elkies28.K28Q033.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138756 : Fin 149155) 359747
    Elkies28.K28Q033.datum082.translatedRoot Elkies28.K28Q033.datum083.translatedRoot Elkies28.K28Q033.datum084.translatedRoot
    Elkies28.K28Q033.datum082.exponent Elkies28.K28Q033.datum083.exponent Elkies28.K28Q033.datum084.exponent
    Elkies28.K28Q033.datum082.root Elkies28.K28Q033.datum083.root Elkies28.K28Q033.datum084.root
    30699 30700 30701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum082 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum082 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum082 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum083 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum083 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum084 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum084 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138756) =
      [(30699, 2), (30700, 2), (30701, 2)])

/-- Fully split scalar CSR row 138757, above 359753. -/
theorem row_138757 : ordinaryPi (FullData.A.row (138757 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 359753) := ⟨Elkies28.K28Q033.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138757 : Fin 149155) 359753
    Elkies28.K28Q033.datum085.translatedRoot Elkies28.K28Q033.datum086.translatedRoot Elkies28.K28Q033.datum087.translatedRoot
    Elkies28.K28Q033.datum085.exponent Elkies28.K28Q033.datum086.exponent Elkies28.K28Q033.datum087.exponent
    Elkies28.K28Q033.datum085.root Elkies28.K28Q033.datum086.root Elkies28.K28Q033.datum087.root
    30702 30703 30704
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum085 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum085 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum086 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum086 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum086 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum087 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum087 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum087 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30704, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138757) =
      [(30702, 2), (30703, 2), (30704, 2)])

/-- Fully split scalar CSR row 138758, above 359761. -/
theorem row_138758 : ordinaryPi (FullData.A.row (138758 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 359761) := ⟨Elkies28.K28Q033.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138758 : Fin 149155) 359761
    Elkies28.K28Q033.datum088.translatedRoot Elkies28.K28Q033.datum089.translatedRoot Elkies28.K28Q033.datum090.translatedRoot
    Elkies28.K28Q033.datum088.exponent Elkies28.K28Q033.datum089.exponent Elkies28.K28Q033.datum090.exponent
    Elkies28.K28Q033.datum088.root Elkies28.K28Q033.datum089.root Elkies28.K28Q033.datum090.root
    30705 30706 30707
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum088 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum088 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum088 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum089 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum089 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum090 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum090 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30707, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138758) =
      [(30705, 2), (30706, 2), (30707, 2)])

/-- Fully split scalar CSR row 138759, above 359783. -/
theorem row_138759 : ordinaryPi (FullData.A.row (138759 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 359783) := ⟨Elkies28.K28Q033.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138759 : Fin 149155) 359783
    Elkies28.K28Q033.datum091.translatedRoot Elkies28.K28Q033.datum092.translatedRoot Elkies28.K28Q033.datum093.translatedRoot
    Elkies28.K28Q033.datum091.exponent Elkies28.K28Q033.datum092.exponent Elkies28.K28Q033.datum093.exponent
    Elkies28.K28Q033.datum091.root Elkies28.K28Q033.datum092.root Elkies28.K28Q033.datum093.root
    30708 30709 30710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum091 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum091 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum092 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum092 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum092 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum093 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum093 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138759) =
      [(30708, 2), (30709, 2), (30710, 2)])

/-- Fully split scalar CSR row 138760, above 359929. -/
theorem row_138760 : ordinaryPi (FullData.A.row (138760 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 359929) := ⟨Elkies28.K28Q033.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138760 : Fin 149155) 359929
    Elkies28.K28Q033.datum099.translatedRoot Elkies28.K28Q033.datum100.translatedRoot Elkies28.K28Q033.datum101.translatedRoot
    Elkies28.K28Q033.datum099.exponent Elkies28.K28Q033.datum100.exponent Elkies28.K28Q033.datum101.exponent
    Elkies28.K28Q033.datum099.root Elkies28.K28Q033.datum100.root Elkies28.K28Q033.datum101.root
    30716 30717 30718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum099 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum099 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum099 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum100 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum100 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum100 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum101 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum101 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138760) =
      [(30716, 2), (30717, 2), (30718, 2)])

/-- Fully split scalar CSR row 138761, above 359981. -/
theorem row_138761 : ordinaryPi (FullData.A.row (138761 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 359981) := ⟨Elkies28.K28Q033.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138761 : Fin 149155) 359981
    Elkies28.K28Q033.datum102.translatedRoot Elkies28.K28Q033.datum103.translatedRoot Elkies28.K28Q033.datum104.translatedRoot
    Elkies28.K28Q033.datum102.exponent Elkies28.K28Q033.datum103.exponent Elkies28.K28Q033.datum104.exponent
    Elkies28.K28Q033.datum102.root Elkies28.K28Q033.datum103.root Elkies28.K28Q033.datum104.root
    30719 30720 30721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum102 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum102 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum102 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum103 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum103 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum103 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum104 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum104 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum104 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138761) =
      [(30719, 2), (30720, 2), (30721, 2)])

/-- Fully split scalar CSR row 138762, above 360037. -/
theorem row_138762 : ordinaryPi (FullData.A.row (138762 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 360037) := ⟨Elkies28.K28Q033.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138762 : Fin 149155) 360037
    Elkies28.K28Q033.datum107.translatedRoot Elkies28.K28Q033.datum108.translatedRoot Elkies28.K28Q033.datum109.translatedRoot
    Elkies28.K28Q033.datum107.exponent Elkies28.K28Q033.datum108.exponent Elkies28.K28Q033.datum109.exponent
    Elkies28.K28Q033.datum107.root Elkies28.K28Q033.datum108.root Elkies28.K28Q033.datum109.root
    30724 30725 30726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum107 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum107 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum107 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum108 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum108 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum108 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum109 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum109 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum109 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138762) =
      [(30724, 2), (30725, 2), (30726, 2)])

/-- Fully split scalar CSR row 138763, above 360089. -/
theorem row_138763 : ordinaryPi (FullData.A.row (138763 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 360089) := ⟨Elkies28.K28Q033.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138763 : Fin 149155) 360089
    Elkies28.K28Q033.datum112.translatedRoot Elkies28.K28Q033.datum113.translatedRoot Elkies28.K28Q033.datum114.translatedRoot
    Elkies28.K28Q033.datum112.exponent Elkies28.K28Q033.datum113.exponent Elkies28.K28Q033.datum114.exponent
    Elkies28.K28Q033.datum112.root Elkies28.K28Q033.datum113.root Elkies28.K28Q033.datum114.root
    30729 30730 30731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum112 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum112 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum112 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum113 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum113 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum113 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum114 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum114 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138763) =
      [(30729, 2), (30730, 2), (30731, 2)])

/-- Fully split scalar CSR row 138764, above 360091. -/
theorem row_138764 : ordinaryPi (FullData.A.row (138764 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 360091) := ⟨Elkies28.K28Q033.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138764 : Fin 149155) 360091
    Elkies28.K28Q033.datum115.translatedRoot Elkies28.K28Q033.datum116.translatedRoot Elkies28.K28Q033.datum117.translatedRoot
    Elkies28.K28Q033.datum115.exponent Elkies28.K28Q033.datum116.exponent Elkies28.K28Q033.datum117.exponent
    Elkies28.K28Q033.datum115.root Elkies28.K28Q033.datum116.root Elkies28.K28Q033.datum117.root
    30732 30733 30734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum115 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum115 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum115 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum116 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum116 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum116 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum117 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum117 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum117 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138764) =
      [(30732, 2), (30733, 2), (30734, 2)])

/-- Fully split scalar CSR row 138765, above 360169. -/
theorem row_138765 : ordinaryPi (FullData.A.row (138765 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 360169) := ⟨Elkies28.K28Q033.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138765 : Fin 149155) 360169
    Elkies28.K28Q033.datum120.translatedRoot Elkies28.K28Q033.datum121.translatedRoot Elkies28.K28Q033.datum122.translatedRoot
    Elkies28.K28Q033.datum120.exponent Elkies28.K28Q033.datum121.exponent Elkies28.K28Q033.datum122.exponent
    Elkies28.K28Q033.datum120.root Elkies28.K28Q033.datum121.root Elkies28.K28Q033.datum122.root
    30737 30738 30739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum120 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum120 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum121 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum121 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum122 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum122 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138765) =
      [(30737, 2), (30738, 2), (30739, 2)])

/-- Fully split scalar CSR row 138766, above 360287. -/
theorem row_138766 : ordinaryPi (FullData.A.row (138766 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 360287) := ⟨Elkies28.K28Q033.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138766 : Fin 149155) 360287
    Elkies28.K28Q033.datum127.translatedRoot Elkies28.K28Q033.datum128.translatedRoot Elkies28.K28Q033.datum129.translatedRoot
    Elkies28.K28Q033.datum127.exponent Elkies28.K28Q033.datum128.exponent Elkies28.K28Q033.datum129.exponent
    Elkies28.K28Q033.datum127.root Elkies28.K28Q033.datum128.root Elkies28.K28Q033.datum129.root
    30744 30745 30746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum127 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum127 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum128 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum128 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum129 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum129 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138766) =
      [(30744, 2), (30745, 2), (30746, 2)])

/-- Fully split scalar CSR row 138767, above 360497. -/
theorem row_138767 : ordinaryPi (FullData.A.row (138767 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 360497) := ⟨Elkies28.K28Q033.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138767 : Fin 149155) 360497
    Elkies28.K28Q033.datum137.translatedRoot Elkies28.K28Q033.datum138.translatedRoot Elkies28.K28Q033.datum139.translatedRoot
    Elkies28.K28Q033.datum137.exponent Elkies28.K28Q033.datum138.exponent Elkies28.K28Q033.datum139.exponent
    Elkies28.K28Q033.datum137.root Elkies28.K28Q033.datum138.root Elkies28.K28Q033.datum139.root
    30754 30755 30756
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum137 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum137 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum138 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum138 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum139 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum139 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum139 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30756, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138767) =
      [(30754, 2), (30755, 2), (30756, 2)])

/-- Fully split scalar CSR row 138768, above 360511. -/
theorem row_138768 : ordinaryPi (FullData.A.row (138768 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 360511) := ⟨Elkies28.K28Q033.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138768 : Fin 149155) 360511
    Elkies28.K28Q033.datum141.translatedRoot Elkies28.K28Q033.datum142.translatedRoot Elkies28.K28Q033.datum143.translatedRoot
    Elkies28.K28Q033.datum141.exponent Elkies28.K28Q033.datum142.exponent Elkies28.K28Q033.datum143.exponent
    Elkies28.K28Q033.datum141.root Elkies28.K28Q033.datum142.root Elkies28.K28Q033.datum143.root
    30758 30759 30760
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum141 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum141 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum142 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum142 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum143 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum143 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum143 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30760, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138768) =
      [(30758, 2), (30759, 2), (30760, 2)])

/-- Fully split scalar CSR row 138769, above 360749. -/
theorem row_138769 : ordinaryPi (FullData.A.row (138769 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 360749) := ⟨Elkies28.K28Q033.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138769 : Fin 149155) 360749
    Elkies28.K28Q033.datum149.translatedRoot Elkies28.K28Q033.datum150.translatedRoot Elkies28.K28Q033.datum151.translatedRoot
    Elkies28.K28Q033.datum149.exponent Elkies28.K28Q033.datum150.exponent Elkies28.K28Q033.datum151.exponent
    Elkies28.K28Q033.datum149.root Elkies28.K28Q033.datum150.root Elkies28.K28Q033.datum151.root
    30766 30767 30768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum149 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum149 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum150 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum150 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum151 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum151 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum151 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138769) =
      [(30766, 2), (30767, 2), (30768, 2)])

/-- Fully split scalar CSR row 138770, above 360769. -/
theorem row_138770 : ordinaryPi (FullData.A.row (138770 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 360769) := ⟨Elkies28.K28Q033.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138770 : Fin 149155) 360769
    Elkies28.K28Q033.datum152.translatedRoot Elkies28.K28Q033.datum153.translatedRoot Elkies28.K28Q033.datum154.translatedRoot
    Elkies28.K28Q033.datum152.exponent Elkies28.K28Q033.datum153.exponent Elkies28.K28Q033.datum154.exponent
    Elkies28.K28Q033.datum152.root Elkies28.K28Q033.datum153.root Elkies28.K28Q033.datum154.root
    30769 30770 30771
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum152 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum152 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum152 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum153 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum153 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum153 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum154 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum154 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum154 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30771, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138770) =
      [(30769, 2), (30770, 2), (30771, 2)])

/-- Fully split scalar CSR row 138771, above 360869. -/
theorem row_138771 : ordinaryPi (FullData.A.row (138771 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 360869) := ⟨Elkies28.K28Q033.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138771 : Fin 149155) 360869
    Elkies28.K28Q033.datum160.translatedRoot Elkies28.K28Q033.datum161.translatedRoot Elkies28.K28Q033.datum162.translatedRoot
    Elkies28.K28Q033.datum160.exponent Elkies28.K28Q033.datum161.exponent Elkies28.K28Q033.datum162.exponent
    Elkies28.K28Q033.datum160.root Elkies28.K28Q033.datum161.root Elkies28.K28Q033.datum162.root
    30777 30778 30779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum160 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum160 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum161 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum161 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum161 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum162 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum162 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum162 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138771) =
      [(30777, 2), (30778, 2), (30779, 2)])

/-- Fully split scalar CSR row 138772, above 360973. -/
theorem row_138772 : ordinaryPi (FullData.A.row (138772 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 360973) := ⟨Elkies28.K28Q033.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138772 : Fin 149155) 360973
    Elkies28.K28Q033.datum167.translatedRoot Elkies28.K28Q033.datum168.translatedRoot Elkies28.K28Q033.datum169.translatedRoot
    Elkies28.K28Q033.datum167.exponent Elkies28.K28Q033.datum168.exponent Elkies28.K28Q033.datum169.exponent
    Elkies28.K28Q033.datum167.root Elkies28.K28Q033.datum168.root Elkies28.K28Q033.datum169.root
    30784 30785 30786
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum167 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum167 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum167 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum168 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum168 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum168 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum169 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum169 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum169 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30786, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138772) =
      [(30784, 2), (30785, 2), (30786, 2)])

/-- Fully split scalar CSR row 138773, above 361001. -/
theorem row_138773 : ordinaryPi (FullData.A.row (138773 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361001) := ⟨Elkies28.K28Q033.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138773 : Fin 149155) 361001
    Elkies28.K28Q033.datum173.translatedRoot Elkies28.K28Q033.datum174.translatedRoot Elkies28.K28Q033.datum175.translatedRoot
    Elkies28.K28Q033.datum173.exponent Elkies28.K28Q033.datum174.exponent Elkies28.K28Q033.datum175.exponent
    Elkies28.K28Q033.datum173.root Elkies28.K28Q033.datum174.root Elkies28.K28Q033.datum175.root
    30790 30791 30792
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum173 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum173 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum174 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum174 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum175 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum175 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30792, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138773) =
      [(30790, 2), (30791, 2), (30792, 2)])

/-- Fully split scalar CSR row 138774, above 361033. -/
theorem row_138774 : ordinaryPi (FullData.A.row (138774 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361033) := ⟨Elkies28.K28Q033.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138774 : Fin 149155) 361033
    Elkies28.K28Q033.datum177.translatedRoot Elkies28.K28Q033.datum178.translatedRoot Elkies28.K28Q033.datum179.translatedRoot
    Elkies28.K28Q033.datum177.exponent Elkies28.K28Q033.datum178.exponent Elkies28.K28Q033.datum179.exponent
    Elkies28.K28Q033.datum177.root Elkies28.K28Q033.datum178.root Elkies28.K28Q033.datum179.root
    30794 30795 30796
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum177 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum177 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum177 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum178 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum178 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum178 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum179 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum179 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30796, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138774) =
      [(30794, 2), (30795, 2), (30796, 2)])

/-- Fully split scalar CSR row 138775, above 361111. -/
theorem row_138775 : ordinaryPi (FullData.A.row (138775 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361111) := ⟨Elkies28.K28Q033.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138775 : Fin 149155) 361111
    Elkies28.K28Q033.datum181.translatedRoot Elkies28.K28Q033.datum182.translatedRoot Elkies28.K28Q033.datum183.translatedRoot
    Elkies28.K28Q033.datum181.exponent Elkies28.K28Q033.datum182.exponent Elkies28.K28Q033.datum183.exponent
    Elkies28.K28Q033.datum181.root Elkies28.K28Q033.datum182.root Elkies28.K28Q033.datum183.root
    30798 30799 30800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum181 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum181 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum182 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum182 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum183 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum183 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138775) =
      [(30798, 2), (30799, 2), (30800, 2)])

/-- Fully split scalar CSR row 138776, above 361223. -/
theorem row_138776 : ordinaryPi (FullData.A.row (138776 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361223) := ⟨Elkies28.K28Q033.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138776 : Fin 149155) 361223
    Elkies28.K28Q033.datum189.translatedRoot Elkies28.K28Q033.datum190.translatedRoot Elkies28.K28Q033.datum191.translatedRoot
    Elkies28.K28Q033.datum189.exponent Elkies28.K28Q033.datum190.exponent Elkies28.K28Q033.datum191.exponent
    Elkies28.K28Q033.datum189.root Elkies28.K28Q033.datum190.root Elkies28.K28Q033.datum191.root
    30806 30807 30808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum189 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum189 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum190 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum190 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum190 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum191 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum191 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum191 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138776) =
      [(30806, 2), (30807, 2), (30808, 2)])

/-- Fully split scalar CSR row 138777, above 361241. -/
theorem row_138777 : ordinaryPi (FullData.A.row (138777 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361241) := ⟨Elkies28.K28Q033.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138777 : Fin 149155) 361241
    Elkies28.K28Q033.datum193.translatedRoot Elkies28.K28Q033.datum194.translatedRoot Elkies28.K28Q033.datum195.translatedRoot
    Elkies28.K28Q033.datum193.exponent Elkies28.K28Q033.datum194.exponent Elkies28.K28Q033.datum195.exponent
    Elkies28.K28Q033.datum193.root Elkies28.K28Q033.datum194.root Elkies28.K28Q033.datum195.root
    30810 30811 30812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum193 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum193 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum194 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum194 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum195 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum195 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum195 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138777) =
      [(30810, 2), (30811, 2), (30812, 2)])

/-- Fully split scalar CSR row 138778, above 361271. -/
theorem row_138778 : ordinaryPi (FullData.A.row (138778 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361271) := ⟨Elkies28.K28Q033.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138778 : Fin 149155) 361271
    Elkies28.K28Q033.datum196.translatedRoot Elkies28.K28Q033.datum197.translatedRoot Elkies28.K28Q033.datum198.translatedRoot
    Elkies28.K28Q033.datum196.exponent Elkies28.K28Q033.datum197.exponent Elkies28.K28Q033.datum198.exponent
    Elkies28.K28Q033.datum196.root Elkies28.K28Q033.datum197.root Elkies28.K28Q033.datum198.root
    30813 30814 30815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum196 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum196 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum196 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum197 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum197 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum197 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum198 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum198 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum198 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138778) =
      [(30813, 2), (30814, 2), (30815, 2)])

/-- Fully split scalar CSR row 138779, above 361321. -/
theorem row_138779 : ordinaryPi (FullData.A.row (138779 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361321) := ⟨Elkies28.K28Q033.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138779 : Fin 149155) 361321
    Elkies28.K28Q033.datum200.translatedRoot Elkies28.K28Q033.datum201.translatedRoot Elkies28.K28Q033.datum202.translatedRoot
    Elkies28.K28Q033.datum200.exponent Elkies28.K28Q033.datum201.exponent Elkies28.K28Q033.datum202.exponent
    Elkies28.K28Q033.datum200.root Elkies28.K28Q033.datum201.root Elkies28.K28Q033.datum202.root
    30817 30818 30819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum200 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum200 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum201 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum201 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum202 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum202 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138779) =
      [(30817, 2), (30818, 2), (30819, 2)])

/-- Fully split scalar CSR row 138780, above 361373. -/
theorem row_138780 : ordinaryPi (FullData.A.row (138780 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361373) := ⟨Elkies28.K28Q033.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138780 : Fin 149155) 361373
    Elkies28.K28Q033.datum207.translatedRoot Elkies28.K28Q033.datum208.translatedRoot Elkies28.K28Q033.datum209.translatedRoot
    Elkies28.K28Q033.datum207.exponent Elkies28.K28Q033.datum208.exponent Elkies28.K28Q033.datum209.exponent
    Elkies28.K28Q033.datum207.root Elkies28.K28Q033.datum208.root Elkies28.K28Q033.datum209.root
    30824 30825 30826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum207 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum207 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum208 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum208 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum208 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum209 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum209 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum209 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138780) =
      [(30824, 2), (30825, 2), (30826, 2)])

/-- Fully split scalar CSR row 138781, above 361411. -/
theorem row_138781 : ordinaryPi (FullData.A.row (138781 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361411) := ⟨Elkies28.K28Q033.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138781 : Fin 149155) 361411
    Elkies28.K28Q033.datum210.translatedRoot Elkies28.K28Q033.datum211.translatedRoot Elkies28.K28Q033.datum212.translatedRoot
    Elkies28.K28Q033.datum210.exponent Elkies28.K28Q033.datum211.exponent Elkies28.K28Q033.datum212.exponent
    Elkies28.K28Q033.datum210.root Elkies28.K28Q033.datum211.root Elkies28.K28Q033.datum212.root
    30827 30828 30829
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum210 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum210 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum211 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum211 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum212 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum212 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30829, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138781) =
      [(30827, 2), (30828, 2), (30829, 2)])

/-- Fully split scalar CSR row 138782, above 361447. -/
theorem row_138782 : ordinaryPi (FullData.A.row (138782 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361447) := ⟨Elkies28.K28Q033.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138782 : Fin 149155) 361447
    Elkies28.K28Q033.datum216.translatedRoot Elkies28.K28Q033.datum217.translatedRoot Elkies28.K28Q033.datum218.translatedRoot
    Elkies28.K28Q033.datum216.exponent Elkies28.K28Q033.datum217.exponent Elkies28.K28Q033.datum218.exponent
    Elkies28.K28Q033.datum216.root Elkies28.K28Q033.datum217.root Elkies28.K28Q033.datum218.root
    30833 30834 30835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum216 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum216 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum217 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum217 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum218 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum218 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138782) =
      [(30833, 2), (30834, 2), (30835, 2)])

/-- Fully split scalar CSR row 138783, above 361523. -/
theorem row_138783 : ordinaryPi (FullData.A.row (138783 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361523) := ⟨Elkies28.K28Q033.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138783 : Fin 149155) 361523
    Elkies28.K28Q033.datum223.translatedRoot Elkies28.K28Q033.datum224.translatedRoot Elkies28.K28Q033.datum225.translatedRoot
    Elkies28.K28Q033.datum223.exponent Elkies28.K28Q033.datum224.exponent Elkies28.K28Q033.datum225.exponent
    Elkies28.K28Q033.datum223.root Elkies28.K28Q033.datum224.root Elkies28.K28Q033.datum225.root
    30840 30841 30842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum223 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum223 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum224 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum224 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum225 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum225 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138783) =
      [(30840, 2), (30841, 2), (30842, 2)])

/-- Fully split scalar CSR row 138784, above 361679. -/
theorem row_138784 : ordinaryPi (FullData.A.row (138784 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361679) := ⟨Elkies28.K28Q033.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138784 : Fin 149155) 361679
    Elkies28.K28Q033.datum232.translatedRoot Elkies28.K28Q033.datum233.translatedRoot Elkies28.K28Q033.datum234.translatedRoot
    Elkies28.K28Q033.datum232.exponent Elkies28.K28Q033.datum233.exponent Elkies28.K28Q033.datum234.exponent
    Elkies28.K28Q033.datum232.root Elkies28.K28Q033.datum233.root Elkies28.K28Q033.datum234.root
    30849 30850 30851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum232 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum232 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum232 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum233 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum233 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum233 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum234 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum234 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138784) =
      [(30849, 2), (30850, 2), (30851, 2)])

/-- Fully split scalar CSR row 138785, above 361793. -/
theorem row_138785 : ordinaryPi (FullData.A.row (138785 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361793) := ⟨Elkies28.K28Q033.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138785 : Fin 149155) 361793
    Elkies28.K28Q033.datum240.translatedRoot Elkies28.K28Q033.datum241.translatedRoot Elkies28.K28Q033.datum242.translatedRoot
    Elkies28.K28Q033.datum240.exponent Elkies28.K28Q033.datum241.exponent Elkies28.K28Q033.datum242.exponent
    Elkies28.K28Q033.datum240.root Elkies28.K28Q033.datum241.root Elkies28.K28Q033.datum242.root
    30857 30858 30859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum240 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum240 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum240 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum241 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum241 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum241 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum242 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum242 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138785) =
      [(30857, 2), (30858, 2), (30859, 2)])

/-- Fully split scalar CSR row 138786, above 361843. -/
theorem row_138786 : ordinaryPi (FullData.A.row (138786 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361843) := ⟨Elkies28.K28Q033.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138786 : Fin 149155) 361843
    Elkies28.K28Q033.datum244.translatedRoot Elkies28.K28Q033.datum245.translatedRoot Elkies28.K28Q033.datum246.translatedRoot
    Elkies28.K28Q033.datum244.exponent Elkies28.K28Q033.datum245.exponent Elkies28.K28Q033.datum246.exponent
    Elkies28.K28Q033.datum244.root Elkies28.K28Q033.datum245.root Elkies28.K28Q033.datum246.root
    30861 30862 30863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum244 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum244 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum245 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum245 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum246 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum246 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138786) =
      [(30861, 2), (30862, 2), (30863, 2)])

/-- Fully split scalar CSR row 138787, above 361901. -/
theorem row_138787 : ordinaryPi (FullData.A.row (138787 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361901) := ⟨Elkies28.K28Q033.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138787 : Fin 149155) 361901
    Elkies28.K28Q033.datum249.translatedRoot Elkies28.K28Q033.datum250.translatedRoot Elkies28.K28Q033.datum251.translatedRoot
    Elkies28.K28Q033.datum249.exponent Elkies28.K28Q033.datum250.exponent Elkies28.K28Q033.datum251.exponent
    Elkies28.K28Q033.datum249.root Elkies28.K28Q033.datum250.root Elkies28.K28Q033.datum251.root
    30866 30867 30868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum249 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum249 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum249 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum250 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum250 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum251 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum251 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138787) =
      [(30866, 2), (30867, 2), (30868, 2)])

/-- Fully split scalar CSR row 138788, above 361927. -/
theorem row_138788 : ordinaryPi (FullData.A.row (138788 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 361927) := ⟨Elkies28.K28Q033.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138788 : Fin 149155) 361927
    Elkies28.K28Q033.datum254.translatedRoot Elkies28.K28Q033.datum255.translatedRoot Elkies28.K28Q033.datum256.translatedRoot
    Elkies28.K28Q033.datum254.exponent Elkies28.K28Q033.datum255.exponent Elkies28.K28Q033.datum256.exponent
    Elkies28.K28Q033.datum254.root Elkies28.K28Q033.datum255.root Elkies28.K28Q033.datum256.root
    30871 30872 30873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum254 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum254 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum255 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum255 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum256 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum256 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138788) =
      [(30871, 2), (30872, 2), (30873, 2)])

/-- Fully split scalar CSR row 138789, above 362099. -/
theorem row_138789 : ordinaryPi (FullData.A.row (138789 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 362099) := ⟨Elkies28.K28Q033.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138789 : Fin 149155) 362099
    Elkies28.K28Q033.datum268.translatedRoot Elkies28.K28Q033.datum269.translatedRoot Elkies28.K28Q033.datum270.translatedRoot
    Elkies28.K28Q033.datum268.exponent Elkies28.K28Q033.datum269.exponent Elkies28.K28Q033.datum270.exponent
    Elkies28.K28Q033.datum268.root Elkies28.K28Q033.datum269.root Elkies28.K28Q033.datum270.root
    30885 30886 30887
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum268 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum268 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum269 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum269 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum270 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum270 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum270 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30887, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138789) =
      [(30885, 2), (30886, 2), (30887, 2)])

/-- Fully split scalar CSR row 138790, above 362137. -/
theorem row_138790 : ordinaryPi (FullData.A.row (138790 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 362137) := ⟨Elkies28.K28Q033.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138790 : Fin 149155) 362137
    Elkies28.K28Q033.datum272.translatedRoot Elkies28.K28Q033.datum273.translatedRoot Elkies28.K28Q033.datum274.translatedRoot
    Elkies28.K28Q033.datum272.exponent Elkies28.K28Q033.datum273.exponent Elkies28.K28Q033.datum274.exponent
    Elkies28.K28Q033.datum272.root Elkies28.K28Q033.datum273.root Elkies28.K28Q033.datum274.root
    30889 30890 30891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum272 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum272 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum273 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum273 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum274 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum274 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138790) =
      [(30889, 2), (30890, 2), (30891, 2)])

/-- Fully split scalar CSR row 138791, above 362177. -/
theorem row_138791 : ordinaryPi (FullData.A.row (138791 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 362177) := ⟨Elkies28.K28Q033.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138791 : Fin 149155) 362177
    Elkies28.K28Q033.datum278.translatedRoot Elkies28.K28Q033.datum279.translatedRoot Elkies28.K28Q033.datum280.translatedRoot
    Elkies28.K28Q033.datum278.exponent Elkies28.K28Q033.datum279.exponent Elkies28.K28Q033.datum280.exponent
    Elkies28.K28Q033.datum278.root Elkies28.K28Q033.datum279.root Elkies28.K28Q033.datum280.root
    30895 30896 30897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum278 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum278 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum279 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum279 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum280 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum280 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum280 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138791) =
      [(30895, 2), (30896, 2), (30897, 2)])

/-- Fully split scalar CSR row 138792, above 362213. -/
theorem row_138792 : ordinaryPi (FullData.A.row (138792 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 362213) := ⟨Elkies28.K28Q033.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138792 : Fin 149155) 362213
    Elkies28.K28Q033.datum282.translatedRoot Elkies28.K28Q033.datum283.translatedRoot Elkies28.K28Q033.datum284.translatedRoot
    Elkies28.K28Q033.datum282.exponent Elkies28.K28Q033.datum283.exponent Elkies28.K28Q033.datum284.exponent
    Elkies28.K28Q033.datum282.root Elkies28.K28Q033.datum283.root Elkies28.K28Q033.datum284.root
    30899 30900 30901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum282 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum282 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum282 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum283 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum283 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum283 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum284 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum284 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138792) =
      [(30899, 2), (30900, 2), (30901, 2)])

/-- Fully split scalar CSR row 138793, above 362281. -/
theorem row_138793 : ordinaryPi (FullData.A.row (138793 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 362281) := ⟨Elkies28.K28Q033.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138793 : Fin 149155) 362281
    Elkies28.K28Q033.datum287.translatedRoot Elkies28.K28Q033.datum288.translatedRoot Elkies28.K28Q033.datum289.translatedRoot
    Elkies28.K28Q033.datum287.exponent Elkies28.K28Q033.datum288.exponent Elkies28.K28Q033.datum289.exponent
    Elkies28.K28Q033.datum287.root Elkies28.K28Q033.datum288.root Elkies28.K28Q033.datum289.root
    30904 30905 30906
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum287 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum287 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum287 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum288 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum288 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum288 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum289 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum289 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum289 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30906, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138793) =
      [(30904, 2), (30905, 2), (30906, 2)])

/-- Fully split scalar CSR row 138794, above 362293. -/
theorem row_138794 : ordinaryPi (FullData.A.row (138794 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 362293) := ⟨Elkies28.K28Q033.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138794 : Fin 149155) 362293
    Elkies28.K28Q033.datum291.translatedRoot Elkies28.K28Q033.datum292.translatedRoot Elkies28.K28Q033.datum293.translatedRoot
    Elkies28.K28Q033.datum291.exponent Elkies28.K28Q033.datum292.exponent Elkies28.K28Q033.datum293.exponent
    Elkies28.K28Q033.datum291.root Elkies28.K28Q033.datum292.root Elkies28.K28Q033.datum293.root
    30908 30909 30910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum291 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum291 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum292 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum292 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum293 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum293 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138794) =
      [(30908, 2), (30909, 2), (30910, 2)])

/-- Fully split scalar CSR row 138795, above 362381. -/
theorem row_138795 : ordinaryPi (FullData.A.row (138795 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 362381) := ⟨Elkies28.K28Q033.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138795 : Fin 149155) 362381
    Elkies28.K28Q033.datum299.translatedRoot Elkies28.K28Q033.datum300.translatedRoot Elkies28.K28Q033.datum301.translatedRoot
    Elkies28.K28Q033.datum299.exponent Elkies28.K28Q033.datum300.exponent Elkies28.K28Q033.datum301.exponent
    Elkies28.K28Q033.datum299.root Elkies28.K28Q033.datum300.root Elkies28.K28Q033.datum301.root
    30916 30917 30918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum299 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum299 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum299 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum300 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum300 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum300 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum301 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum301 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138795) =
      [(30916, 2), (30917, 2), (30918, 2)])

/-- Fully split scalar CSR row 138796, above 362521. -/
theorem row_138796 : ordinaryPi (FullData.A.row (138796 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 362521) := ⟨Elkies28.K28Q033.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138796 : Fin 149155) 362521
    Elkies28.K28Q033.datum308.translatedRoot Elkies28.K28Q033.datum309.translatedRoot Elkies28.K28Q033.datum310.translatedRoot
    Elkies28.K28Q033.datum308.exponent Elkies28.K28Q033.datum309.exponent Elkies28.K28Q033.datum310.exponent
    Elkies28.K28Q033.datum308.root Elkies28.K28Q033.datum309.root Elkies28.K28Q033.datum310.root
    30925 30926 30927
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum308 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum308 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum309 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum309 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum310 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum310 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum310 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30927, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138796) =
      [(30925, 2), (30926, 2), (30927, 2)])

/-- Fully split scalar CSR row 138797, above 362693. -/
theorem row_138797 : ordinaryPi (FullData.A.row (138797 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 362693) := ⟨Elkies28.K28Q033.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138797 : Fin 149155) 362693
    Elkies28.K28Q033.datum315.translatedRoot Elkies28.K28Q033.datum316.translatedRoot Elkies28.K28Q033.datum317.translatedRoot
    Elkies28.K28Q033.datum315.exponent Elkies28.K28Q033.datum316.exponent Elkies28.K28Q033.datum317.exponent
    Elkies28.K28Q033.datum315.root Elkies28.K28Q033.datum316.root Elkies28.K28Q033.datum317.root
    30932 30933 30934
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum315 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum315 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum316 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum316 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum316 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum317 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum317 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30934, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138797) =
      [(30932, 2), (30933, 2), (30934, 2)])

/-- Fully split scalar CSR row 138798, above 362863. -/
theorem row_138798 : ordinaryPi (FullData.A.row (138798 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 362863) := ⟨Elkies28.K28Q033.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138798 : Fin 149155) 362863
    Elkies28.K28Q033.datum323.translatedRoot Elkies28.K28Q033.datum324.translatedRoot Elkies28.K28Q033.datum325.translatedRoot
    Elkies28.K28Q033.datum323.exponent Elkies28.K28Q033.datum324.exponent Elkies28.K28Q033.datum325.exponent
    Elkies28.K28Q033.datum323.root Elkies28.K28Q033.datum324.root Elkies28.K28Q033.datum325.root
    30940 30941 30942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum323 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum323 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum324 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum324 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum325 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum325 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138798) =
      [(30940, 2), (30941, 2), (30942, 2)])

/-- Fully split scalar CSR row 138799, above 362927. -/
theorem row_138799 : ordinaryPi (FullData.A.row (138799 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 362927) := ⟨Elkies28.K28Q033.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138799 : Fin 149155) 362927
    Elkies28.K28Q033.datum327.translatedRoot Elkies28.K28Q033.datum328.translatedRoot Elkies28.K28Q033.datum329.translatedRoot
    Elkies28.K28Q033.datum327.exponent Elkies28.K28Q033.datum328.exponent Elkies28.K28Q033.datum329.exponent
    Elkies28.K28Q033.datum327.root Elkies28.K28Q033.datum328.root Elkies28.K28Q033.datum329.root
    30944 30945 30946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum327 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum327 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum327 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum328 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum328 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum329 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum329 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138799) =
      [(30944, 2), (30945, 2), (30946, 2)])

/-- Fully split scalar CSR row 138800, above 363017. -/
theorem row_138800 : ordinaryPi (FullData.A.row (138800 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 363017) := ⟨Elkies28.K28Q033.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138800 : Fin 149155) 363017
    Elkies28.K28Q033.datum332.translatedRoot Elkies28.K28Q033.datum333.translatedRoot Elkies28.K28Q033.datum334.translatedRoot
    Elkies28.K28Q033.datum332.exponent Elkies28.K28Q033.datum333.exponent Elkies28.K28Q033.datum334.exponent
    Elkies28.K28Q033.datum332.root Elkies28.K28Q033.datum333.root Elkies28.K28Q033.datum334.root
    30949 30950 30951
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum332 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum332 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum333 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum333 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum334 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum334 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30951, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138800) =
      [(30949, 2), (30950, 2), (30951, 2)])

/-- Fully split scalar CSR row 138801, above 363061. -/
theorem row_138801 : ordinaryPi (FullData.A.row (138801 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 363061) := ⟨Elkies28.K28Q033.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138801 : Fin 149155) 363061
    Elkies28.K28Q033.datum339.translatedRoot Elkies28.K28Q033.datum340.translatedRoot Elkies28.K28Q033.datum341.translatedRoot
    Elkies28.K28Q033.datum339.exponent Elkies28.K28Q033.datum340.exponent Elkies28.K28Q033.datum341.exponent
    Elkies28.K28Q033.datum339.root Elkies28.K28Q033.datum340.root Elkies28.K28Q033.datum341.root
    30956 30957 30958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum339 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum339 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum339 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum340 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum340 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum341 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum341 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum341 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138801) =
      [(30956, 2), (30957, 2), (30958, 2)])

/-- Fully split scalar CSR row 138802, above 363161. -/
theorem row_138802 : ordinaryPi (FullData.A.row (138802 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 363161) := ⟨Elkies28.K28Q033.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138802 : Fin 149155) 363161
    Elkies28.K28Q033.datum344.translatedRoot Elkies28.K28Q033.datum345.translatedRoot Elkies28.K28Q033.datum346.translatedRoot
    Elkies28.K28Q033.datum344.exponent Elkies28.K28Q033.datum345.exponent Elkies28.K28Q033.datum346.exponent
    Elkies28.K28Q033.datum344.root Elkies28.K28Q033.datum345.root Elkies28.K28Q033.datum346.root
    30961 30962 30963
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum344 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum344 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum345 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum345 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum346 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum346 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30963, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138802) =
      [(30961, 2), (30962, 2), (30963, 2)])

/-- Fully split scalar CSR row 138803, above 363179. -/
theorem row_138803 : ordinaryPi (FullData.A.row (138803 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 363179) := ⟨Elkies28.K28Q033.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138803 : Fin 149155) 363179
    Elkies28.K28Q033.datum348.translatedRoot Elkies28.K28Q033.datum349.translatedRoot Elkies28.K28Q033.datum350.translatedRoot
    Elkies28.K28Q033.datum348.exponent Elkies28.K28Q033.datum349.exponent Elkies28.K28Q033.datum350.exponent
    Elkies28.K28Q033.datum348.root Elkies28.K28Q033.datum349.root Elkies28.K28Q033.datum350.root
    30965 30966 30967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum348 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum348 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum349 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum349 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum350 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum350 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138803) =
      [(30965, 2), (30966, 2), (30967, 2)])

/-- Fully split scalar CSR row 138804, above 363343. -/
theorem row_138804 : ordinaryPi (FullData.A.row (138804 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 363343) := ⟨Elkies28.K28Q033.datum358.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138804 : Fin 149155) 363343
    Elkies28.K28Q033.datum358.translatedRoot Elkies28.K28Q033.datum359.translatedRoot Elkies28.K28Q033.datum360.translatedRoot
    Elkies28.K28Q033.datum358.exponent Elkies28.K28Q033.datum359.exponent Elkies28.K28Q033.datum360.exponent
    Elkies28.K28Q033.datum358.root Elkies28.K28Q033.datum359.root Elkies28.K28Q033.datum360.root
    30975 30976 30977
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum358 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum358 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum358 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum359 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum359 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum360 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum360 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30977, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138804) =
      [(30975, 2), (30976, 2), (30977, 2)])

/-- Fully split scalar CSR row 138805, above 363523. -/
theorem row_138805 : ordinaryPi (FullData.A.row (138805 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 363523) := ⟨Elkies28.K28Q033.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138805 : Fin 149155) 363523
    Elkies28.K28Q033.datum370.translatedRoot Elkies28.K28Q033.datum371.translatedRoot Elkies28.K28Q033.datum372.translatedRoot
    Elkies28.K28Q033.datum370.exponent Elkies28.K28Q033.datum371.exponent Elkies28.K28Q033.datum372.exponent
    Elkies28.K28Q033.datum370.root Elkies28.K28Q033.datum371.root Elkies28.K28Q033.datum372.root
    30987 30988 30989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum370 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum370 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum370 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum371 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum371 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum372 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum372 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138805) =
      [(30987, 2), (30988, 2), (30989, 2)])

/-- Fully split scalar CSR row 138806, above 363563. -/
theorem row_138806 : ordinaryPi (FullData.A.row (138806 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 363563) := ⟨Elkies28.K28Q033.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138806 : Fin 149155) 363563
    Elkies28.K28Q033.datum378.translatedRoot Elkies28.K28Q033.datum379.translatedRoot Elkies28.K28Q033.datum380.translatedRoot
    Elkies28.K28Q033.datum378.exponent Elkies28.K28Q033.datum379.exponent Elkies28.K28Q033.datum380.exponent
    Elkies28.K28Q033.datum378.root Elkies28.K28Q033.datum379.root Elkies28.K28Q033.datum380.root
    30995 30996 30997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum378 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum378 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum379 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum379 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum379 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum380 ∈ Elkies28.K28C154.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum380 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum380 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138806) =
      [(30995, 2), (30996, 2), (30997, 2)])

/-- Fully split scalar CSR row 138807, above 363731. -/
theorem row_138807 : ordinaryPi (FullData.A.row (138807 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 363731) := ⟨Elkies28.K28Q033.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138807 : Fin 149155) 363731
    Elkies28.K28Q033.datum389.translatedRoot Elkies28.K28Q033.datum390.translatedRoot Elkies28.K28Q033.datum391.translatedRoot
    Elkies28.K28Q033.datum389.exponent Elkies28.K28Q033.datum390.exponent Elkies28.K28Q033.datum391.exponent
    Elkies28.K28Q033.datum389.root Elkies28.K28Q033.datum390.root Elkies28.K28Q033.datum391.root
    31006 31007 31008
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum389 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum389 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum390 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum390 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum391 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum391 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31008, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138807) =
      [(31006, 2), (31007, 2), (31008, 2)])

/-- Fully split scalar CSR row 138808, above 364073. -/
theorem row_138808 : ordinaryPi (FullData.A.row (138808 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 364073) := ⟨Elkies28.K28Q034.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138808 : Fin 149155) 364073
    Elkies28.K28Q034.datum007.translatedRoot Elkies28.K28Q034.datum008.translatedRoot Elkies28.K28Q034.datum009.translatedRoot
    Elkies28.K28Q034.datum007.exponent Elkies28.K28Q034.datum008.exponent Elkies28.K28Q034.datum009.exponent
    Elkies28.K28Q034.datum007.root Elkies28.K28Q034.datum008.root Elkies28.K28Q034.datum009.root
    31024 31025 31026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum007 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum007 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum008 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum008 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum009 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum009 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138808) =
      [(31024, 2), (31025, 2), (31026, 2)])

/-- Fully split scalar CSR row 138809, above 364171. -/
theorem row_138809 : ordinaryPi (FullData.A.row (138809 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 364171) := ⟨Elkies28.K28Q034.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138809 : Fin 149155) 364171
    Elkies28.K28Q034.datum012.translatedRoot Elkies28.K28Q034.datum013.translatedRoot Elkies28.K28Q034.datum014.translatedRoot
    Elkies28.K28Q034.datum012.exponent Elkies28.K28Q034.datum013.exponent Elkies28.K28Q034.datum014.exponent
    Elkies28.K28Q034.datum012.root Elkies28.K28Q034.datum013.root Elkies28.K28Q034.datum014.root
    31029 31030 31031
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum012 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum012 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum013 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum013 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum014 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum014 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31031, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138809) =
      [(31029, 2), (31030, 2), (31031, 2)])

/-- Fully split scalar CSR row 138810, above 364183. -/
theorem row_138810 : ordinaryPi (FullData.A.row (138810 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 364183) := ⟨Elkies28.K28Q034.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138810 : Fin 149155) 364183
    Elkies28.K28Q034.datum015.translatedRoot Elkies28.K28Q034.datum016.translatedRoot Elkies28.K28Q034.datum017.translatedRoot
    Elkies28.K28Q034.datum015.exponent Elkies28.K28Q034.datum016.exponent Elkies28.K28Q034.datum017.exponent
    Elkies28.K28Q034.datum015.root Elkies28.K28Q034.datum016.root Elkies28.K28Q034.datum017.root
    31032 31033 31034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum015 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum015 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum016 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum016 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum016 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum017 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum017 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum017 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138810) =
      [(31032, 2), (31033, 2), (31034, 2)])

/-- Fully split scalar CSR row 138811, above 364187. -/
theorem row_138811 : ordinaryPi (FullData.A.row (138811 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 364187) := ⟨Elkies28.K28Q034.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138811 : Fin 149155) 364187
    Elkies28.K28Q034.datum018.translatedRoot Elkies28.K28Q034.datum019.translatedRoot Elkies28.K28Q034.datum020.translatedRoot
    Elkies28.K28Q034.datum018.exponent Elkies28.K28Q034.datum019.exponent Elkies28.K28Q034.datum020.exponent
    Elkies28.K28Q034.datum018.root Elkies28.K28Q034.datum019.root Elkies28.K28Q034.datum020.root
    31035 31036 31037
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum018 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum018 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum018 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum019 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum019 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum020 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum020 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31037, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138811) =
      [(31035, 2), (31036, 2), (31037, 2)])

/-- Fully split scalar CSR row 138812, above 364223. -/
theorem row_138812 : ordinaryPi (FullData.A.row (138812 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 364223) := ⟨Elkies28.K28Q034.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138812 : Fin 149155) 364223
    Elkies28.K28Q034.datum022.translatedRoot Elkies28.K28Q034.datum023.translatedRoot Elkies28.K28Q034.datum024.translatedRoot
    Elkies28.K28Q034.datum022.exponent Elkies28.K28Q034.datum023.exponent Elkies28.K28Q034.datum024.exponent
    Elkies28.K28Q034.datum022.root Elkies28.K28Q034.datum023.root Elkies28.K28Q034.datum024.root
    31039 31040 31041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum022 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum022 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum022 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum023 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum023 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum024 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum024 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138812) =
      [(31039, 2), (31040, 2), (31041, 2)])

/-- Fully split scalar CSR row 138813, above 364267. -/
theorem row_138813 : ordinaryPi (FullData.A.row (138813 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 364267) := ⟨Elkies28.K28Q034.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138813 : Fin 149155) 364267
    Elkies28.K28Q034.datum026.translatedRoot Elkies28.K28Q034.datum027.translatedRoot Elkies28.K28Q034.datum028.translatedRoot
    Elkies28.K28Q034.datum026.exponent Elkies28.K28Q034.datum027.exponent Elkies28.K28Q034.datum028.exponent
    Elkies28.K28Q034.datum026.root Elkies28.K28Q034.datum027.root Elkies28.K28Q034.datum028.root
    31043 31044 31045
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum026 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum026 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum026 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum027 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum027 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum027 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum028 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum028 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum028 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31045, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138813) =
      [(31043, 2), (31044, 2), (31045, 2)])

/-- Fully split scalar CSR row 138814, above 364379. -/
theorem row_138814 : ordinaryPi (FullData.A.row (138814 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 364379) := ⟨Elkies28.K28Q034.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138814 : Fin 149155) 364379
    Elkies28.K28Q034.datum035.translatedRoot Elkies28.K28Q034.datum036.translatedRoot Elkies28.K28Q034.datum037.translatedRoot
    Elkies28.K28Q034.datum035.exponent Elkies28.K28Q034.datum036.exponent Elkies28.K28Q034.datum037.exponent
    Elkies28.K28Q034.datum035.root Elkies28.K28Q034.datum036.root Elkies28.K28Q034.datum037.root
    31052 31053 31054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum035 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum035 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum035 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum036 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum036 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum036 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum037 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum037 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138814) =
      [(31052, 2), (31053, 2), (31054, 2)])

/-- Fully split scalar CSR row 138815, above 364411. -/
theorem row_138815 : ordinaryPi (FullData.A.row (138815 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 364411) := ⟨Elkies28.K28Q034.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138815 : Fin 149155) 364411
    Elkies28.K28Q034.datum038.translatedRoot Elkies28.K28Q034.datum039.translatedRoot Elkies28.K28Q034.datum040.translatedRoot
    Elkies28.K28Q034.datum038.exponent Elkies28.K28Q034.datum039.exponent Elkies28.K28Q034.datum040.exponent
    Elkies28.K28Q034.datum038.root Elkies28.K28Q034.datum039.root Elkies28.K28Q034.datum040.root
    31055 31056 31057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum038 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum038 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum039 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum039 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum040 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum040 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum040 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138815) =
      [(31055, 2), (31056, 2), (31057, 2)])

/-- Fully split scalar CSR row 138816, above 364601. -/
theorem row_138816 : ordinaryPi (FullData.A.row (138816 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 364601) := ⟨Elkies28.K28Q034.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138816 : Fin 149155) 364601
    Elkies28.K28Q034.datum052.translatedRoot Elkies28.K28Q034.datum053.translatedRoot Elkies28.K28Q034.datum054.translatedRoot
    Elkies28.K28Q034.datum052.exponent Elkies28.K28Q034.datum053.exponent Elkies28.K28Q034.datum054.exponent
    Elkies28.K28Q034.datum052.root Elkies28.K28Q034.datum053.root Elkies28.K28Q034.datum054.root
    31069 31070 31071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum052 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum052 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum053 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum053 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum053 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum054 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum054 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138816) =
      [(31069, 2), (31070, 2), (31071, 2)])

/-- Fully split scalar CSR row 138817, above 364643. -/
theorem row_138817 : ordinaryPi (FullData.A.row (138817 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 364643) := ⟨Elkies28.K28Q034.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138817 : Fin 149155) 364643
    Elkies28.K28Q034.datum057.translatedRoot Elkies28.K28Q034.datum058.translatedRoot Elkies28.K28Q034.datum059.translatedRoot
    Elkies28.K28Q034.datum057.exponent Elkies28.K28Q034.datum058.exponent Elkies28.K28Q034.datum059.exponent
    Elkies28.K28Q034.datum057.root Elkies28.K28Q034.datum058.root Elkies28.K28Q034.datum059.root
    31074 31075 31076
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum057 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum057 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum058 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum058 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum059 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum059 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31076, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138817) =
      [(31074, 2), (31075, 2), (31076, 2)])

/-- Fully split scalar CSR row 138818, above 364829. -/
theorem row_138818 : ordinaryPi (FullData.A.row (138818 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 364829) := ⟨Elkies28.K28Q034.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138818 : Fin 149155) 364829
    Elkies28.K28Q034.datum068.translatedRoot Elkies28.K28Q034.datum069.translatedRoot Elkies28.K28Q034.datum070.translatedRoot
    Elkies28.K28Q034.datum068.exponent Elkies28.K28Q034.datum069.exponent Elkies28.K28Q034.datum070.exponent
    Elkies28.K28Q034.datum068.root Elkies28.K28Q034.datum069.root Elkies28.K28Q034.datum070.root
    31085 31086 31087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum068 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum068 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum069 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum069 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum070 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum070 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138818) =
      [(31085, 2), (31086, 2), (31087, 2)])

/-- Fully split scalar CSR row 138819, above 364883. -/
theorem row_138819 : ordinaryPi (FullData.A.row (138819 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 364883) := ⟨Elkies28.K28Q034.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138819 : Fin 149155) 364883
    Elkies28.K28Q034.datum073.translatedRoot Elkies28.K28Q034.datum074.translatedRoot Elkies28.K28Q034.datum075.translatedRoot
    Elkies28.K28Q034.datum073.exponent Elkies28.K28Q034.datum074.exponent Elkies28.K28Q034.datum075.exponent
    Elkies28.K28Q034.datum073.root Elkies28.K28Q034.datum074.root Elkies28.K28Q034.datum075.root
    31090 31091 31092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum073 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum073 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum073 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum074 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum074 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum074 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum075 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum075 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum075 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138819) =
      [(31090, 2), (31091, 2), (31092, 2)])

/-- Fully split scalar CSR row 138820, above 364891. -/
theorem row_138820 : ordinaryPi (FullData.A.row (138820 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 364891) := ⟨Elkies28.K28Q034.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138820 : Fin 149155) 364891
    Elkies28.K28Q034.datum076.translatedRoot Elkies28.K28Q034.datum077.translatedRoot Elkies28.K28Q034.datum078.translatedRoot
    Elkies28.K28Q034.datum076.exponent Elkies28.K28Q034.datum077.exponent Elkies28.K28Q034.datum078.exponent
    Elkies28.K28Q034.datum076.root Elkies28.K28Q034.datum077.root Elkies28.K28Q034.datum078.root
    31093 31094 31095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum076 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum076 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum077 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum077 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum078 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum078 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138820) =
      [(31093, 2), (31094, 2), (31095, 2)])

/-- Fully split scalar CSR row 138821, above 365017. -/
theorem row_138821 : ordinaryPi (FullData.A.row (138821 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 365017) := ⟨Elkies28.K28Q034.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138821 : Fin 149155) 365017
    Elkies28.K28Q034.datum084.translatedRoot Elkies28.K28Q034.datum085.translatedRoot Elkies28.K28Q034.datum086.translatedRoot
    Elkies28.K28Q034.datum084.exponent Elkies28.K28Q034.datum085.exponent Elkies28.K28Q034.datum086.exponent
    Elkies28.K28Q034.datum084.root Elkies28.K28Q034.datum085.root Elkies28.K28Q034.datum086.root
    31101 31102 31103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum084 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum084 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum085 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum085 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum086 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum086 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum086 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138821) =
      [(31101, 2), (31102, 2), (31103, 2)])

/-- Fully split scalar CSR row 138822, above 365021. -/
theorem row_138822 : ordinaryPi (FullData.A.row (138822 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 365021) := ⟨Elkies28.K28Q034.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138822 : Fin 149155) 365021
    Elkies28.K28Q034.datum087.translatedRoot Elkies28.K28Q034.datum088.translatedRoot Elkies28.K28Q034.datum089.translatedRoot
    Elkies28.K28Q034.datum087.exponent Elkies28.K28Q034.datum088.exponent Elkies28.K28Q034.datum089.exponent
    Elkies28.K28Q034.datum087.root Elkies28.K28Q034.datum088.root Elkies28.K28Q034.datum089.root
    31104 31105 31106
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum087 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum087 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum087 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum088 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum088 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum088 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum089 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum089 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31106, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138822) =
      [(31104, 2), (31105, 2), (31106, 2)])

/-- Fully split scalar CSR row 138823, above 365039. -/
theorem row_138823 : ordinaryPi (FullData.A.row (138823 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 365039) := ⟨Elkies28.K28Q034.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138823 : Fin 149155) 365039
    Elkies28.K28Q034.datum090.translatedRoot Elkies28.K28Q034.datum091.translatedRoot Elkies28.K28Q034.datum092.translatedRoot
    Elkies28.K28Q034.datum090.exponent Elkies28.K28Q034.datum091.exponent Elkies28.K28Q034.datum092.exponent
    Elkies28.K28Q034.datum090.root Elkies28.K28Q034.datum091.root Elkies28.K28Q034.datum092.root
    31107 31108 31109
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum090 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum090 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum091 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum091 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum092 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum092 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum092 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31109, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138823) =
      [(31107, 2), (31108, 2), (31109, 2)])

/-- Fully split scalar CSR row 138824, above 365063. -/
theorem row_138824 : ordinaryPi (FullData.A.row (138824 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 365063) := ⟨Elkies28.K28Q034.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138824 : Fin 149155) 365063
    Elkies28.K28Q034.datum093.translatedRoot Elkies28.K28Q034.datum094.translatedRoot Elkies28.K28Q034.datum095.translatedRoot
    Elkies28.K28Q034.datum093.exponent Elkies28.K28Q034.datum094.exponent Elkies28.K28Q034.datum095.exponent
    Elkies28.K28Q034.datum093.root Elkies28.K28Q034.datum094.root Elkies28.K28Q034.datum095.root
    31110 31111 31112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum093 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum093 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum094 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum094 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum094 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum095 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum095 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138824) =
      [(31110, 2), (31111, 2), (31112, 2)])

/-- Fully split scalar CSR row 138825, above 365089. -/
theorem row_138825 : ordinaryPi (FullData.A.row (138825 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 365089) := ⟨Elkies28.K28Q034.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138825 : Fin 149155) 365089
    Elkies28.K28Q034.datum097.translatedRoot Elkies28.K28Q034.datum098.translatedRoot Elkies28.K28Q034.datum099.translatedRoot
    Elkies28.K28Q034.datum097.exponent Elkies28.K28Q034.datum098.exponent Elkies28.K28Q034.datum099.exponent
    Elkies28.K28Q034.datum097.root Elkies28.K28Q034.datum098.root Elkies28.K28Q034.datum099.root
    31114 31115 31116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum097 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum097 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum098 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum098 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum098 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum099 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum099 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum099 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138825) =
      [(31114, 2), (31115, 2), (31116, 2)])

/-- Fully split scalar CSR row 138826, above 365129. -/
theorem row_138826 : ordinaryPi (FullData.A.row (138826 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 365129) := ⟨Elkies28.K28Q034.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138826 : Fin 149155) 365129
    Elkies28.K28Q034.datum101.translatedRoot Elkies28.K28Q034.datum102.translatedRoot Elkies28.K28Q034.datum103.translatedRoot
    Elkies28.K28Q034.datum101.exponent Elkies28.K28Q034.datum102.exponent Elkies28.K28Q034.datum103.exponent
    Elkies28.K28Q034.datum101.root Elkies28.K28Q034.datum102.root Elkies28.K28Q034.datum103.root
    31118 31119 31120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum101 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum101 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum102 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum102 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum102 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum103 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum103 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum103 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138826) =
      [(31118, 2), (31119, 2), (31120, 2)])

/-- Fully split scalar CSR row 138827, above 365159. -/
theorem row_138827 : ordinaryPi (FullData.A.row (138827 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 365159) := ⟨Elkies28.K28Q034.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138827 : Fin 149155) 365159
    Elkies28.K28Q034.datum105.translatedRoot Elkies28.K28Q034.datum106.translatedRoot Elkies28.K28Q034.datum107.translatedRoot
    Elkies28.K28Q034.datum105.exponent Elkies28.K28Q034.datum106.exponent Elkies28.K28Q034.datum107.exponent
    Elkies28.K28Q034.datum105.root Elkies28.K28Q034.datum106.root Elkies28.K28Q034.datum107.root
    31122 31123 31124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum105 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum105 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum105 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum106 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum106 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum106 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum107 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum107 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum107 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138827) =
      [(31122, 2), (31123, 2), (31124, 2)])

/-- Fully split scalar CSR row 138828, above 365297. -/
theorem row_138828 : ordinaryPi (FullData.A.row (138828 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 365297) := ⟨Elkies28.K28Q034.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138828 : Fin 149155) 365297
    Elkies28.K28Q034.datum116.translatedRoot Elkies28.K28Q034.datum117.translatedRoot Elkies28.K28Q034.datum118.translatedRoot
    Elkies28.K28Q034.datum116.exponent Elkies28.K28Q034.datum117.exponent Elkies28.K28Q034.datum118.exponent
    Elkies28.K28Q034.datum116.root Elkies28.K28Q034.datum117.root Elkies28.K28Q034.datum118.root
    31133 31134 31135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum116 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum116 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum116 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum117 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum117 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum117 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum118 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum118 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum118 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138828) =
      [(31133, 2), (31134, 2), (31135, 2)])

/-- Fully split scalar CSR row 138829, above 365357. -/
theorem row_138829 : ordinaryPi (FullData.A.row (138829 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 365357) := ⟨Elkies28.K28Q034.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138829 : Fin 149155) 365357
    Elkies28.K28Q034.datum120.translatedRoot Elkies28.K28Q034.datum121.translatedRoot Elkies28.K28Q034.datum122.translatedRoot
    Elkies28.K28Q034.datum120.exponent Elkies28.K28Q034.datum121.exponent Elkies28.K28Q034.datum122.exponent
    Elkies28.K28Q034.datum120.root Elkies28.K28Q034.datum121.root Elkies28.K28Q034.datum122.root
    31137 31138 31139
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum120 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum120 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum121 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum121 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum122 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum122 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31139, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138829) =
      [(31137, 2), (31138, 2), (31139, 2)])

/-- Fully split scalar CSR row 138830, above 365369. -/
theorem row_138830 : ordinaryPi (FullData.A.row (138830 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 365369) := ⟨Elkies28.K28Q034.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138830 : Fin 149155) 365369
    Elkies28.K28Q034.datum123.translatedRoot Elkies28.K28Q034.datum124.translatedRoot Elkies28.K28Q034.datum125.translatedRoot
    Elkies28.K28Q034.datum123.exponent Elkies28.K28Q034.datum124.exponent Elkies28.K28Q034.datum125.exponent
    Elkies28.K28Q034.datum123.root Elkies28.K28Q034.datum124.root Elkies28.K28Q034.datum125.root
    31140 31141 31142
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum123 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum123 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum124 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum124 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum125 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum125 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31142, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138830) =
      [(31140, 2), (31141, 2), (31142, 2)])

/-- Fully split scalar CSR row 138831, above 365591. -/
theorem row_138831 : ordinaryPi (FullData.A.row (138831 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 365591) := ⟨Elkies28.K28Q034.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138831 : Fin 149155) 365591
    Elkies28.K28Q034.datum137.translatedRoot Elkies28.K28Q034.datum138.translatedRoot Elkies28.K28Q034.datum139.translatedRoot
    Elkies28.K28Q034.datum137.exponent Elkies28.K28Q034.datum138.exponent Elkies28.K28Q034.datum139.exponent
    Elkies28.K28Q034.datum137.root Elkies28.K28Q034.datum138.root Elkies28.K28Q034.datum139.root
    31154 31155 31156
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum137 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum137 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum138 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum138 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum139 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum139 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum139 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31156, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138831) =
      [(31154, 2), (31155, 2), (31156, 2)])

/-- Fully split scalar CSR row 138832, above 365779. -/
theorem row_138832 : ordinaryPi (FullData.A.row (138832 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 365779) := ⟨Elkies28.K28Q034.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138832 : Fin 149155) 365779
    Elkies28.K28Q034.datum148.translatedRoot Elkies28.K28Q034.datum149.translatedRoot Elkies28.K28Q034.datum150.translatedRoot
    Elkies28.K28Q034.datum148.exponent Elkies28.K28Q034.datum149.exponent Elkies28.K28Q034.datum150.exponent
    Elkies28.K28Q034.datum148.root Elkies28.K28Q034.datum149.root Elkies28.K28Q034.datum150.root
    31165 31166 31167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum148 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum148 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum149 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum149 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum150 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum150 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138832) =
      [(31165, 2), (31166, 2), (31167, 2)])

/-- Fully split scalar CSR row 138833, above 365837. -/
theorem row_138833 : ordinaryPi (FullData.A.row (138833 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 365837) := ⟨Elkies28.K28Q034.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138833 : Fin 149155) 365837
    Elkies28.K28Q034.datum153.translatedRoot Elkies28.K28Q034.datum154.translatedRoot Elkies28.K28Q034.datum155.translatedRoot
    Elkies28.K28Q034.datum153.exponent Elkies28.K28Q034.datum154.exponent Elkies28.K28Q034.datum155.exponent
    Elkies28.K28Q034.datum153.root Elkies28.K28Q034.datum154.root Elkies28.K28Q034.datum155.root
    31170 31171 31172
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum153 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum153 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum153 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum154 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum154 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum154 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum155 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum155 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31172, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138833) =
      [(31170, 2), (31171, 2), (31172, 2)])

/-- Fully split scalar CSR row 138834, above 365941. -/
theorem row_138834 : ordinaryPi (FullData.A.row (138834 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 365941) := ⟨Elkies28.K28Q034.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138834 : Fin 149155) 365941
    Elkies28.K28Q034.datum158.translatedRoot Elkies28.K28Q034.datum159.translatedRoot Elkies28.K28Q034.datum160.translatedRoot
    Elkies28.K28Q034.datum158.exponent Elkies28.K28Q034.datum159.exponent Elkies28.K28Q034.datum160.exponent
    Elkies28.K28Q034.datum158.root Elkies28.K28Q034.datum159.root Elkies28.K28Q034.datum160.root
    31175 31176 31177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum158 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum158 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum158 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum159 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum159 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum160 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum160 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138834) =
      [(31175, 2), (31176, 2), (31177, 2)])

/-- Fully split scalar CSR row 138835, above 366193. -/
theorem row_138835 : ordinaryPi (FullData.A.row (138835 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366193) := ⟨Elkies28.K28Q034.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138835 : Fin 149155) 366193
    Elkies28.K28Q034.datum171.translatedRoot Elkies28.K28Q034.datum172.translatedRoot Elkies28.K28Q034.datum173.translatedRoot
    Elkies28.K28Q034.datum171.exponent Elkies28.K28Q034.datum172.exponent Elkies28.K28Q034.datum173.exponent
    Elkies28.K28Q034.datum171.root Elkies28.K28Q034.datum172.root Elkies28.K28Q034.datum173.root
    31188 31189 31190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum171 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum171 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum171 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum172 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum172 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum172 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum173 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum173 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138835) =
      [(31188, 2), (31189, 2), (31190, 2)])

/-- Fully split scalar CSR row 138836, above 366239. -/
theorem row_138836 : ordinaryPi (FullData.A.row (138836 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366239) := ⟨Elkies28.K28Q034.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138836 : Fin 149155) 366239
    Elkies28.K28Q034.datum178.translatedRoot Elkies28.K28Q034.datum179.translatedRoot Elkies28.K28Q034.datum180.translatedRoot
    Elkies28.K28Q034.datum178.exponent Elkies28.K28Q034.datum179.exponent Elkies28.K28Q034.datum180.exponent
    Elkies28.K28Q034.datum178.root Elkies28.K28Q034.datum179.root Elkies28.K28Q034.datum180.root
    31195 31196 31197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum178 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum178 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum178 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum179 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum179 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum180 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum180 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138836) =
      [(31195, 2), (31196, 2), (31197, 2)])

/-- Fully split scalar CSR row 138837, above 366259. -/
theorem row_138837 : ordinaryPi (FullData.A.row (138837 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366259) := ⟨Elkies28.K28Q034.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138837 : Fin 149155) 366259
    Elkies28.K28Q034.datum181.translatedRoot Elkies28.K28Q034.datum182.translatedRoot Elkies28.K28Q034.datum183.translatedRoot
    Elkies28.K28Q034.datum181.exponent Elkies28.K28Q034.datum182.exponent Elkies28.K28Q034.datum183.exponent
    Elkies28.K28Q034.datum181.root Elkies28.K28Q034.datum182.root Elkies28.K28Q034.datum183.root
    31198 31199 31200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum181 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum181 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum182 ∈ Elkies28.K28C155.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum182 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum183 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum183 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138837) =
      [(31198, 2), (31199, 2), (31200, 2)])

/-- Fully split scalar CSR row 138838, above 366313. -/
theorem row_138838 : ordinaryPi (FullData.A.row (138838 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366313) := ⟨Elkies28.K28Q034.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138838 : Fin 149155) 366313
    Elkies28.K28Q034.datum189.translatedRoot Elkies28.K28Q034.datum190.translatedRoot Elkies28.K28Q034.datum191.translatedRoot
    Elkies28.K28Q034.datum189.exponent Elkies28.K28Q034.datum190.exponent Elkies28.K28Q034.datum191.exponent
    Elkies28.K28Q034.datum189.root Elkies28.K28Q034.datum190.root Elkies28.K28Q034.datum191.root
    31206 31207 31208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum189 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum189 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum190 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum190 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum190 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum191 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum191 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum191 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138838) =
      [(31206, 2), (31207, 2), (31208, 2)])

/-- Fully split scalar CSR row 138839, above 366341. -/
theorem row_138839 : ordinaryPi (FullData.A.row (138839 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366341) := ⟨Elkies28.K28Q034.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138839 : Fin 149155) 366341
    Elkies28.K28Q034.datum193.translatedRoot Elkies28.K28Q034.datum194.translatedRoot Elkies28.K28Q034.datum195.translatedRoot
    Elkies28.K28Q034.datum193.exponent Elkies28.K28Q034.datum194.exponent Elkies28.K28Q034.datum195.exponent
    Elkies28.K28Q034.datum193.root Elkies28.K28Q034.datum194.root Elkies28.K28Q034.datum195.root
    31210 31211 31212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum193 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum193 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum194 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum194 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum195 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum195 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum195 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138839) =
      [(31210, 2), (31211, 2), (31212, 2)])

/-- Fully split scalar CSR row 138840, above 366347. -/
theorem row_138840 : ordinaryPi (FullData.A.row (138840 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366347) := ⟨Elkies28.K28Q034.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138840 : Fin 149155) 366347
    Elkies28.K28Q034.datum196.translatedRoot Elkies28.K28Q034.datum197.translatedRoot Elkies28.K28Q034.datum198.translatedRoot
    Elkies28.K28Q034.datum196.exponent Elkies28.K28Q034.datum197.exponent Elkies28.K28Q034.datum198.exponent
    Elkies28.K28Q034.datum196.root Elkies28.K28Q034.datum197.root Elkies28.K28Q034.datum198.root
    31213 31214 31215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum196 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum196 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum196 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum197 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum197 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum197 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum198 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum198 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum198 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138840) =
      [(31213, 2), (31214, 2), (31215, 2)])

/-- Fully split scalar CSR row 138841, above 366419. -/
theorem row_138841 : ordinaryPi (FullData.A.row (138841 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366419) := ⟨Elkies28.K28Q034.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138841 : Fin 149155) 366419
    Elkies28.K28Q034.datum200.translatedRoot Elkies28.K28Q034.datum201.translatedRoot Elkies28.K28Q034.datum202.translatedRoot
    Elkies28.K28Q034.datum200.exponent Elkies28.K28Q034.datum201.exponent Elkies28.K28Q034.datum202.exponent
    Elkies28.K28Q034.datum200.root Elkies28.K28Q034.datum201.root Elkies28.K28Q034.datum202.root
    31217 31218 31219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum200 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum200 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum201 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum201 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum202 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum202 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138841) =
      [(31217, 2), (31218, 2), (31219, 2)])

/-- Fully split scalar CSR row 138842, above 366479. -/
theorem row_138842 : ordinaryPi (FullData.A.row (138842 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366479) := ⟨Elkies28.K28Q034.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138842 : Fin 149155) 366479
    Elkies28.K28Q034.datum206.translatedRoot Elkies28.K28Q034.datum207.translatedRoot Elkies28.K28Q034.datum208.translatedRoot
    Elkies28.K28Q034.datum206.exponent Elkies28.K28Q034.datum207.exponent Elkies28.K28Q034.datum208.exponent
    Elkies28.K28Q034.datum206.root Elkies28.K28Q034.datum207.root Elkies28.K28Q034.datum208.root
    31223 31224 31225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum206 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum206 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum207 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum207 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum208 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum208 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum208 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138842) =
      [(31223, 2), (31224, 2), (31225, 2)])

/-- Fully split scalar CSR row 138843, above 366497. -/
theorem row_138843 : ordinaryPi (FullData.A.row (138843 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366497) := ⟨Elkies28.K28Q034.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138843 : Fin 149155) 366497
    Elkies28.K28Q034.datum209.translatedRoot Elkies28.K28Q034.datum210.translatedRoot Elkies28.K28Q034.datum211.translatedRoot
    Elkies28.K28Q034.datum209.exponent Elkies28.K28Q034.datum210.exponent Elkies28.K28Q034.datum211.exponent
    Elkies28.K28Q034.datum209.root Elkies28.K28Q034.datum210.root Elkies28.K28Q034.datum211.root
    31226 31227 31228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum209 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum209 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum209 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum210 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum210 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum211 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum211 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138843) =
      [(31226, 2), (31227, 2), (31228, 2)])

/-- Fully split scalar CSR row 138844, above 366599. -/
theorem row_138844 : ordinaryPi (FullData.A.row (138844 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366599) := ⟨Elkies28.K28Q034.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138844 : Fin 149155) 366599
    Elkies28.K28Q034.datum217.translatedRoot Elkies28.K28Q034.datum218.translatedRoot Elkies28.K28Q034.datum219.translatedRoot
    Elkies28.K28Q034.datum217.exponent Elkies28.K28Q034.datum218.exponent Elkies28.K28Q034.datum219.exponent
    Elkies28.K28Q034.datum217.root Elkies28.K28Q034.datum218.root Elkies28.K28Q034.datum219.root
    31234 31235 31236
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum217 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum217 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum218 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum218 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum219 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum219 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum219 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31236, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138844) =
      [(31234, 2), (31235, 2), (31236, 2)])

/-- Fully split scalar CSR row 138845, above 366697. -/
theorem row_138845 : ordinaryPi (FullData.A.row (138845 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366697) := ⟨Elkies28.K28Q034.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138845 : Fin 149155) 366697
    Elkies28.K28Q034.datum223.translatedRoot Elkies28.K28Q034.datum224.translatedRoot Elkies28.K28Q034.datum225.translatedRoot
    Elkies28.K28Q034.datum223.exponent Elkies28.K28Q034.datum224.exponent Elkies28.K28Q034.datum225.exponent
    Elkies28.K28Q034.datum223.root Elkies28.K28Q034.datum224.root Elkies28.K28Q034.datum225.root
    31240 31241 31242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum223 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum223 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum224 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum224 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum225 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum225 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138845) =
      [(31240, 2), (31241, 2), (31242, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
