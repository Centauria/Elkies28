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
/-- Fully split scalar CSR row 134646, above 60647. -/
theorem row_134646 : ordinaryPi (FullData.A.row (134646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 60647) := ⟨Elkies28.K28R030.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134646 : Fin 149155) 60647
    Elkies28.K28R030.datum030.translatedRoot Elkies28.K28R030.datum031.translatedRoot Elkies28.K28R030.datum032.translatedRoot
    Elkies28.K28R030.datum030.exponent Elkies28.K28R030.datum031.exponent Elkies28.K28R030.datum032.exponent
    Elkies28.K28R030.datum030.root Elkies28.K28R030.datum031.root Elkies28.K28R030.datum032.root
    6047 6048 6049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum030 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum030 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum031 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum031 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum032 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum032 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134646) =
      [(6047, 2), (6048, 2), (6049, 2)])

/-- Fully split scalar CSR row 134647, above 60649. -/
theorem row_134647 : ordinaryPi (FullData.A.row (134647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 60649) := ⟨Elkies28.K28R030.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134647 : Fin 149155) 60649
    Elkies28.K28R030.datum033.translatedRoot Elkies28.K28R030.datum034.translatedRoot Elkies28.K28R030.datum035.translatedRoot
    Elkies28.K28R030.datum033.exponent Elkies28.K28R030.datum034.exponent Elkies28.K28R030.datum035.exponent
    Elkies28.K28R030.datum033.root Elkies28.K28R030.datum034.root Elkies28.K28R030.datum035.root
    6050 6051 6052
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum033 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum033 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum034 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum034 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum035 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum035 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6052, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134647) =
      [(6050, 2), (6051, 2), (6052, 2)])

/-- Fully split scalar CSR row 134648, above 60679. -/
theorem row_134648 : ordinaryPi (FullData.A.row (134648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 60679) := ⟨Elkies28.K28R030.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134648 : Fin 149155) 60679
    Elkies28.K28R030.datum037.translatedRoot Elkies28.K28R030.datum038.translatedRoot Elkies28.K28R030.datum039.translatedRoot
    Elkies28.K28R030.datum037.exponent Elkies28.K28R030.datum038.exponent Elkies28.K28R030.datum039.exponent
    Elkies28.K28R030.datum037.root Elkies28.K28R030.datum038.root Elkies28.K28R030.datum039.root
    6054 6055 6056
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum037 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum037 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum038 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum038 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum039 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum039 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6056, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134648) =
      [(6054, 2), (6055, 2), (6056, 2)])

/-- Fully split scalar CSR row 134649, above 60757. -/
theorem row_134649 : ordinaryPi (FullData.A.row (134649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 60757) := ⟨Elkies28.K28R030.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134649 : Fin 149155) 60757
    Elkies28.K28R030.datum043.translatedRoot Elkies28.K28R030.datum044.translatedRoot Elkies28.K28R030.datum045.translatedRoot
    Elkies28.K28R030.datum043.exponent Elkies28.K28R030.datum044.exponent Elkies28.K28R030.datum045.exponent
    Elkies28.K28R030.datum043.root Elkies28.K28R030.datum044.root Elkies28.K28R030.datum045.root
    6060 6061 6062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum043 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum043 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum044 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum044 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum045 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum045 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134649) =
      [(6060, 2), (6061, 2), (6062, 2)])

/-- Fully split scalar CSR row 134650, above 60917. -/
theorem row_134650 : ordinaryPi (FullData.A.row (134650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 60917) := ⟨Elkies28.K28R030.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134650 : Fin 149155) 60917
    Elkies28.K28R030.datum055.translatedRoot Elkies28.K28R030.datum056.translatedRoot Elkies28.K28R030.datum057.translatedRoot
    Elkies28.K28R030.datum055.exponent Elkies28.K28R030.datum056.exponent Elkies28.K28R030.datum057.exponent
    Elkies28.K28R030.datum055.root Elkies28.K28R030.datum056.root Elkies28.K28R030.datum057.root
    6072 6073 6074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum055 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum055 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum056 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum056 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum057 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum057 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134650) =
      [(6072, 2), (6073, 2), (6074, 2)])

/-- Fully split scalar CSR row 134651, above 60943. -/
theorem row_134651 : ordinaryPi (FullData.A.row (134651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 60943) := ⟨Elkies28.K28R030.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134651 : Fin 149155) 60943
    Elkies28.K28R030.datum059.translatedRoot Elkies28.K28R030.datum060.translatedRoot Elkies28.K28R030.datum061.translatedRoot
    Elkies28.K28R030.datum059.exponent Elkies28.K28R030.datum060.exponent Elkies28.K28R030.datum061.exponent
    Elkies28.K28R030.datum059.root Elkies28.K28R030.datum060.root Elkies28.K28R030.datum061.root
    6076 6077 6078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum059 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum059 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum060 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum060 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum061 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum061 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134651) =
      [(6076, 2), (6077, 2), (6078, 2)])

/-- Fully split scalar CSR row 134652, above 61001. -/
theorem row_134652 : ordinaryPi (FullData.A.row (134652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61001) := ⟨Elkies28.K28R030.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134652 : Fin 149155) 61001
    Elkies28.K28R030.datum063.translatedRoot Elkies28.K28R030.datum064.translatedRoot Elkies28.K28R030.datum065.translatedRoot
    Elkies28.K28R030.datum063.exponent Elkies28.K28R030.datum064.exponent Elkies28.K28R030.datum065.exponent
    Elkies28.K28R030.datum063.root Elkies28.K28R030.datum064.root Elkies28.K28R030.datum065.root
    6080 6081 6082
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum063 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum063 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum064 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum064 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum065 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum065 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6082, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134652) =
      [(6080, 2), (6081, 2), (6082, 2)])

/-- Fully split scalar CSR row 134653, above 61031. -/
theorem row_134653 : ordinaryPi (FullData.A.row (134653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61031) := ⟨Elkies28.K28R030.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134653 : Fin 149155) 61031
    Elkies28.K28R030.datum067.translatedRoot Elkies28.K28R030.datum068.translatedRoot Elkies28.K28R030.datum069.translatedRoot
    Elkies28.K28R030.datum067.exponent Elkies28.K28R030.datum068.exponent Elkies28.K28R030.datum069.exponent
    Elkies28.K28R030.datum067.root Elkies28.K28R030.datum068.root Elkies28.K28R030.datum069.root
    6084 6085 6086
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum067 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum067 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum068 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum068 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum069 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum069 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6086, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134653) =
      [(6084, 2), (6085, 2), (6086, 2)])

/-- Fully split scalar CSR row 134654, above 61051. -/
theorem row_134654 : ordinaryPi (FullData.A.row (134654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61051) := ⟨Elkies28.K28R030.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134654 : Fin 149155) 61051
    Elkies28.K28R030.datum071.translatedRoot Elkies28.K28R030.datum072.translatedRoot Elkies28.K28R030.datum073.translatedRoot
    Elkies28.K28R030.datum071.exponent Elkies28.K28R030.datum072.exponent Elkies28.K28R030.datum073.exponent
    Elkies28.K28R030.datum071.root Elkies28.K28R030.datum072.root Elkies28.K28R030.datum073.root
    6088 6089 6090
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum071 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum071 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum072 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum072 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum073 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum073 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6090, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134654) =
      [(6088, 2), (6089, 2), (6090, 2)])

/-- Fully split scalar CSR row 134655, above 61153. -/
theorem row_134655 : ordinaryPi (FullData.A.row (134655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61153) := ⟨Elkies28.K28R030.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134655 : Fin 149155) 61153
    Elkies28.K28R030.datum078.translatedRoot Elkies28.K28R030.datum079.translatedRoot Elkies28.K28R030.datum080.translatedRoot
    Elkies28.K28R030.datum078.exponent Elkies28.K28R030.datum079.exponent Elkies28.K28R030.datum080.exponent
    Elkies28.K28R030.datum078.root Elkies28.K28R030.datum079.root Elkies28.K28R030.datum080.root
    6095 6096 6097
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum078 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum078 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum079 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum079 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum080 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum080 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6097, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134655) =
      [(6095, 2), (6096, 2), (6097, 2)])

/-- Fully split scalar CSR row 134656, above 61169. -/
theorem row_134656 : ordinaryPi (FullData.A.row (134656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61169) := ⟨Elkies28.K28R030.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134656 : Fin 149155) 61169
    Elkies28.K28R030.datum081.translatedRoot Elkies28.K28R030.datum082.translatedRoot Elkies28.K28R030.datum083.translatedRoot
    Elkies28.K28R030.datum081.exponent Elkies28.K28R030.datum082.exponent Elkies28.K28R030.datum083.exponent
    Elkies28.K28R030.datum081.root Elkies28.K28R030.datum082.root Elkies28.K28R030.datum083.root
    6098 6099 6100
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum081 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum081 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum082 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum082 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum083 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum083 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6100, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134656) =
      [(6098, 2), (6099, 2), (6100, 2)])

/-- Fully split scalar CSR row 134657, above 61211. -/
theorem row_134657 : ordinaryPi (FullData.A.row (134657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61211) := ⟨Elkies28.K28R030.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134657 : Fin 149155) 61211
    Elkies28.K28R030.datum084.translatedRoot Elkies28.K28R030.datum085.translatedRoot Elkies28.K28R030.datum086.translatedRoot
    Elkies28.K28R030.datum084.exponent Elkies28.K28R030.datum085.exponent Elkies28.K28R030.datum086.exponent
    Elkies28.K28R030.datum084.root Elkies28.K28R030.datum085.root Elkies28.K28R030.datum086.root
    6101 6102 6103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum084 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum084 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum085 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum085 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum086 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum086 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134657) =
      [(6101, 2), (6102, 2), (6103, 2)])

/-- Fully split scalar CSR row 134658, above 61223. -/
theorem row_134658 : ordinaryPi (FullData.A.row (134658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61223) := ⟨Elkies28.K28R030.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134658 : Fin 149155) 61223
    Elkies28.K28R030.datum087.translatedRoot Elkies28.K28R030.datum088.translatedRoot Elkies28.K28R030.datum089.translatedRoot
    Elkies28.K28R030.datum087.exponent Elkies28.K28R030.datum088.exponent Elkies28.K28R030.datum089.exponent
    Elkies28.K28R030.datum087.root Elkies28.K28R030.datum088.root Elkies28.K28R030.datum089.root
    6104 6105 6106
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum087 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum087 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum088 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum088 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum089 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum089 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6106, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134658) =
      [(6104, 2), (6105, 2), (6106, 2)])

/-- Fully split scalar CSR row 134659, above 61331. -/
theorem row_134659 : ordinaryPi (FullData.A.row (134659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61331) := ⟨Elkies28.K28R030.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134659 : Fin 149155) 61331
    Elkies28.K28R030.datum093.translatedRoot Elkies28.K28R030.datum094.translatedRoot Elkies28.K28R030.datum095.translatedRoot
    Elkies28.K28R030.datum093.exponent Elkies28.K28R030.datum094.exponent Elkies28.K28R030.datum095.exponent
    Elkies28.K28R030.datum093.root Elkies28.K28R030.datum094.root Elkies28.K28R030.datum095.root
    6110 6111 6112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum093 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum093 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum094 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum094 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum095 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum095 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134659) =
      [(6110, 2), (6111, 2), (6112, 2)])

/-- Fully split scalar CSR row 134660, above 61339. -/
theorem row_134660 : ordinaryPi (FullData.A.row (134660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61339) := ⟨Elkies28.K28R030.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134660 : Fin 149155) 61339
    Elkies28.K28R030.datum097.translatedRoot Elkies28.K28R030.datum098.translatedRoot Elkies28.K28R030.datum099.translatedRoot
    Elkies28.K28R030.datum097.exponent Elkies28.K28R030.datum098.exponent Elkies28.K28R030.datum099.exponent
    Elkies28.K28R030.datum097.root Elkies28.K28R030.datum098.root Elkies28.K28R030.datum099.root
    6114 6115 6116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum097 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum097 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum098 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum098 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum099 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum099 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134660) =
      [(6114, 2), (6115, 2), (6116, 2)])

/-- Fully split scalar CSR row 134661, above 61343. -/
theorem row_134661 : ordinaryPi (FullData.A.row (134661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61343) := ⟨Elkies28.K28R030.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134661 : Fin 149155) 61343
    Elkies28.K28R030.datum100.translatedRoot Elkies28.K28R030.datum101.translatedRoot Elkies28.K28R030.datum102.translatedRoot
    Elkies28.K28R030.datum100.exponent Elkies28.K28R030.datum101.exponent Elkies28.K28R030.datum102.exponent
    Elkies28.K28R030.datum100.root Elkies28.K28R030.datum101.root Elkies28.K28R030.datum102.root
    6117 6118 6119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum100 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum100 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum101 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum101 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum102 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum102 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134661) =
      [(6117, 2), (6118, 2), (6119, 2)])

/-- Fully split scalar CSR row 134662, above 61463. -/
theorem row_134662 : ordinaryPi (FullData.A.row (134662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61463) := ⟨Elkies28.K28R030.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134662 : Fin 149155) 61463
    Elkies28.K28R030.datum110.translatedRoot Elkies28.K28R030.datum111.translatedRoot Elkies28.K28R030.datum112.translatedRoot
    Elkies28.K28R030.datum110.exponent Elkies28.K28R030.datum111.exponent Elkies28.K28R030.datum112.exponent
    Elkies28.K28R030.datum110.root Elkies28.K28R030.datum111.root Elkies28.K28R030.datum112.root
    6127 6128 6129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum110 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum110 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum111 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum111 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum112 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum112 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134662) =
      [(6127, 2), (6128, 2), (6129, 2)])

/-- Fully split scalar CSR row 134663, above 61471. -/
theorem row_134663 : ordinaryPi (FullData.A.row (134663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61471) := ⟨Elkies28.K28R030.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134663 : Fin 149155) 61471
    Elkies28.K28R030.datum113.translatedRoot Elkies28.K28R030.datum114.translatedRoot Elkies28.K28R030.datum115.translatedRoot
    Elkies28.K28R030.datum113.exponent Elkies28.K28R030.datum114.exponent Elkies28.K28R030.datum115.exponent
    Elkies28.K28R030.datum113.root Elkies28.K28R030.datum114.root Elkies28.K28R030.datum115.root
    6130 6131 6132
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum113 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum113 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum114 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum114 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum115 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum115 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6132, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134663) =
      [(6130, 2), (6131, 2), (6132, 2)])

/-- Fully split scalar CSR row 134664, above 61603. -/
theorem row_134664 : ordinaryPi (FullData.A.row (134664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61603) := ⟨Elkies28.K28R030.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134664 : Fin 149155) 61603
    Elkies28.K28R030.datum124.translatedRoot Elkies28.K28R030.datum125.translatedRoot Elkies28.K28R030.datum126.translatedRoot
    Elkies28.K28R030.datum124.exponent Elkies28.K28R030.datum125.exponent Elkies28.K28R030.datum126.exponent
    Elkies28.K28R030.datum124.root Elkies28.K28R030.datum125.root Elkies28.K28R030.datum126.root
    6141 6142 6143
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum124 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum124 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum125 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum125 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum126 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum126 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6143, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134664) =
      [(6141, 2), (6142, 2), (6143, 2)])

/-- Fully split scalar CSR row 134665, above 61681. -/
theorem row_134665 : ordinaryPi (FullData.A.row (134665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61681) := ⟨Elkies28.K28R030.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134665 : Fin 149155) 61681
    Elkies28.K28R030.datum132.translatedRoot Elkies28.K28R030.datum133.translatedRoot Elkies28.K28R030.datum134.translatedRoot
    Elkies28.K28R030.datum132.exponent Elkies28.K28R030.datum133.exponent Elkies28.K28R030.datum134.exponent
    Elkies28.K28R030.datum132.root Elkies28.K28R030.datum133.root Elkies28.K28R030.datum134.root
    6149 6150 6151
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum132 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum132 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum133 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum133 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum134 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum134 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6151, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134665) =
      [(6149, 2), (6150, 2), (6151, 2)])

/-- Fully split scalar CSR row 134666, above 61751. -/
theorem row_134666 : ordinaryPi (FullData.A.row (134666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61751) := ⟨Elkies28.K28R030.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134666 : Fin 149155) 61751
    Elkies28.K28R030.datum137.translatedRoot Elkies28.K28R030.datum138.translatedRoot Elkies28.K28R030.datum139.translatedRoot
    Elkies28.K28R030.datum137.exponent Elkies28.K28R030.datum138.exponent Elkies28.K28R030.datum139.exponent
    Elkies28.K28R030.datum137.root Elkies28.K28R030.datum138.root Elkies28.K28R030.datum139.root
    6154 6155 6156
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum137 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum137 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum138 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum138 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum139 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum139 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6156, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134666) =
      [(6154, 2), (6155, 2), (6156, 2)])

/-- Fully split scalar CSR row 134667, above 61781. -/
theorem row_134667 : ordinaryPi (FullData.A.row (134667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61781) := ⟨Elkies28.K28R030.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134667 : Fin 149155) 61781
    Elkies28.K28R030.datum141.translatedRoot Elkies28.K28R030.datum142.translatedRoot Elkies28.K28R030.datum143.translatedRoot
    Elkies28.K28R030.datum141.exponent Elkies28.K28R030.datum142.exponent Elkies28.K28R030.datum143.exponent
    Elkies28.K28R030.datum141.root Elkies28.K28R030.datum142.root Elkies28.K28R030.datum143.root
    6158 6159 6160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum141 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum141 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum142 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum142 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum143 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum143 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134667) =
      [(6158, 2), (6159, 2), (6160, 2)])

/-- Fully split scalar CSR row 134668, above 61837. -/
theorem row_134668 : ordinaryPi (FullData.A.row (134668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61837) := ⟨Elkies28.K28R030.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134668 : Fin 149155) 61837
    Elkies28.K28R030.datum145.translatedRoot Elkies28.K28R030.datum146.translatedRoot Elkies28.K28R030.datum147.translatedRoot
    Elkies28.K28R030.datum145.exponent Elkies28.K28R030.datum146.exponent Elkies28.K28R030.datum147.exponent
    Elkies28.K28R030.datum145.root Elkies28.K28R030.datum146.root Elkies28.K28R030.datum147.root
    6162 6163 6164
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum145 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum145 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum146 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum146 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum147 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum147 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6164, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134668) =
      [(6162, 2), (6163, 2), (6164, 2)])

/-- Fully split scalar CSR row 134669, above 61843. -/
theorem row_134669 : ordinaryPi (FullData.A.row (134669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61843) := ⟨Elkies28.K28R030.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134669 : Fin 149155) 61843
    Elkies28.K28R030.datum148.translatedRoot Elkies28.K28R030.datum149.translatedRoot Elkies28.K28R030.datum150.translatedRoot
    Elkies28.K28R030.datum148.exponent Elkies28.K28R030.datum149.exponent Elkies28.K28R030.datum150.exponent
    Elkies28.K28R030.datum148.root Elkies28.K28R030.datum149.root Elkies28.K28R030.datum150.root
    6165 6166 6167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum148 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum148 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum149 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum149 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum150 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum150 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134669) =
      [(6165, 2), (6166, 2), (6167, 2)])

/-- Fully split scalar CSR row 134670, above 61879. -/
theorem row_134670 : ordinaryPi (FullData.A.row (134670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 61879) := ⟨Elkies28.K28R030.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134670 : Fin 149155) 61879
    Elkies28.K28R030.datum152.translatedRoot Elkies28.K28R030.datum153.translatedRoot Elkies28.K28R030.datum154.translatedRoot
    Elkies28.K28R030.datum152.exponent Elkies28.K28R030.datum153.exponent Elkies28.K28R030.datum154.exponent
    Elkies28.K28R030.datum152.root Elkies28.K28R030.datum153.root Elkies28.K28R030.datum154.root
    6169 6170 6171
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum152 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum152 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum153 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum153 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum154 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum154 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6171, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134670) =
      [(6169, 2), (6170, 2), (6171, 2)])

/-- Fully split scalar CSR row 134671, above 62143. -/
theorem row_134671 : ordinaryPi (FullData.A.row (134671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 62143) := ⟨Elkies28.K28R030.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134671 : Fin 149155) 62143
    Elkies28.K28R030.datum169.translatedRoot Elkies28.K28R030.datum170.translatedRoot Elkies28.K28R030.datum171.translatedRoot
    Elkies28.K28R030.datum169.exponent Elkies28.K28R030.datum170.exponent Elkies28.K28R030.datum171.exponent
    Elkies28.K28R030.datum169.root Elkies28.K28R030.datum170.root Elkies28.K28R030.datum171.root
    6186 6187 6188
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum169 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum169 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum170 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum170 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum171 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum171 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6188, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134671) =
      [(6186, 2), (6187, 2), (6188, 2)])

/-- Fully split scalar CSR row 134672, above 62171. -/
theorem row_134672 : ordinaryPi (FullData.A.row (134672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 62171) := ⟨Elkies28.K28R030.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134672 : Fin 149155) 62171
    Elkies28.K28R030.datum172.translatedRoot Elkies28.K28R030.datum173.translatedRoot Elkies28.K28R030.datum174.translatedRoot
    Elkies28.K28R030.datum172.exponent Elkies28.K28R030.datum173.exponent Elkies28.K28R030.datum174.exponent
    Elkies28.K28R030.datum172.root Elkies28.K28R030.datum173.root Elkies28.K28R030.datum174.root
    6189 6190 6191
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum172 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum172 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum173 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum173 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum174 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum174 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6191, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134672) =
      [(6189, 2), (6190, 2), (6191, 2)])

/-- Fully split scalar CSR row 134673, above 62483. -/
theorem row_134673 : ordinaryPi (FullData.A.row (134673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 62483) := ⟨Elkies28.K28R030.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134673 : Fin 149155) 62483
    Elkies28.K28R030.datum193.translatedRoot Elkies28.K28R030.datum194.translatedRoot Elkies28.K28R030.datum195.translatedRoot
    Elkies28.K28R030.datum193.exponent Elkies28.K28R030.datum194.exponent Elkies28.K28R030.datum195.exponent
    Elkies28.K28R030.datum193.root Elkies28.K28R030.datum194.root Elkies28.K28R030.datum195.root
    6210 6211 6212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum193 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum193 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum194 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum194 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum195 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum195 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134673) =
      [(6210, 2), (6211, 2), (6212, 2)])

/-- Fully split scalar CSR row 134674, above 62603. -/
theorem row_134674 : ordinaryPi (FullData.A.row (134674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 62603) := ⟨Elkies28.K28R031.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134674 : Fin 149155) 62603
    Elkies28.K28R031.datum005.translatedRoot Elkies28.K28R031.datum006.translatedRoot Elkies28.K28R031.datum007.translatedRoot
    Elkies28.K28R031.datum005.exponent Elkies28.K28R031.datum006.exponent Elkies28.K28R031.datum007.exponent
    Elkies28.K28R031.datum005.root Elkies28.K28R031.datum006.root Elkies28.K28R031.datum007.root
    6222 6223 6224
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum005 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum005 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum006 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum006 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum007 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum007 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6224, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134674) =
      [(6222, 2), (6223, 2), (6224, 2)])

/-- Fully split scalar CSR row 134675, above 62627. -/
theorem row_134675 : ordinaryPi (FullData.A.row (134675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 62627) := ⟨Elkies28.K28R031.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134675 : Fin 149155) 62627
    Elkies28.K28R031.datum009.translatedRoot Elkies28.K28R031.datum010.translatedRoot Elkies28.K28R031.datum011.translatedRoot
    Elkies28.K28R031.datum009.exponent Elkies28.K28R031.datum010.exponent Elkies28.K28R031.datum011.exponent
    Elkies28.K28R031.datum009.root Elkies28.K28R031.datum010.root Elkies28.K28R031.datum011.root
    6226 6227 6228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum009 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum009 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum010 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum010 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum011 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum011 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134675) =
      [(6226, 2), (6227, 2), (6228, 2)])

/-- Fully split scalar CSR row 134676, above 62827. -/
theorem row_134676 : ordinaryPi (FullData.A.row (134676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 62827) := ⟨Elkies28.K28R031.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134676 : Fin 149155) 62827
    Elkies28.K28R031.datum021.translatedRoot Elkies28.K28R031.datum022.translatedRoot Elkies28.K28R031.datum023.translatedRoot
    Elkies28.K28R031.datum021.exponent Elkies28.K28R031.datum022.exponent Elkies28.K28R031.datum023.exponent
    Elkies28.K28R031.datum021.root Elkies28.K28R031.datum022.root Elkies28.K28R031.datum023.root
    6238 6239 6240
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum021 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum021 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum022 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum022 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum023 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum023 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6240, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134676) =
      [(6238, 2), (6239, 2), (6240, 2)])

/-- Fully split scalar CSR row 134677, above 62869. -/
theorem row_134677 : ordinaryPi (FullData.A.row (134677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 62869) := ⟨Elkies28.K28R031.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134677 : Fin 149155) 62869
    Elkies28.K28R031.datum025.translatedRoot Elkies28.K28R031.datum026.translatedRoot Elkies28.K28R031.datum027.translatedRoot
    Elkies28.K28R031.datum025.exponent Elkies28.K28R031.datum026.exponent Elkies28.K28R031.datum027.exponent
    Elkies28.K28R031.datum025.root Elkies28.K28R031.datum026.root Elkies28.K28R031.datum027.root
    6242 6243 6244
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum025 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum025 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum026 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum026 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum027 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum027 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6244, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134677) =
      [(6242, 2), (6243, 2), (6244, 2)])

/-- Fully split scalar CSR row 134678, above 62903. -/
theorem row_134678 : ordinaryPi (FullData.A.row (134678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 62903) := ⟨Elkies28.K28R031.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134678 : Fin 149155) 62903
    Elkies28.K28R031.datum029.translatedRoot Elkies28.K28R031.datum030.translatedRoot Elkies28.K28R031.datum031.translatedRoot
    Elkies28.K28R031.datum029.exponent Elkies28.K28R031.datum030.exponent Elkies28.K28R031.datum031.exponent
    Elkies28.K28R031.datum029.root Elkies28.K28R031.datum030.root Elkies28.K28R031.datum031.root
    6246 6247 6248
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum029 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum029 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum030 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum030 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum031 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum031 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6248, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134678) =
      [(6246, 2), (6247, 2), (6248, 2)])

/-- Fully split scalar CSR row 134679, above 63029. -/
theorem row_134679 : ordinaryPi (FullData.A.row (134679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63029) := ⟨Elkies28.K28R031.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134679 : Fin 149155) 63029
    Elkies28.K28R031.datum039.translatedRoot Elkies28.K28R031.datum040.translatedRoot Elkies28.K28R031.datum041.translatedRoot
    Elkies28.K28R031.datum039.exponent Elkies28.K28R031.datum040.exponent Elkies28.K28R031.datum041.exponent
    Elkies28.K28R031.datum039.root Elkies28.K28R031.datum040.root Elkies28.K28R031.datum041.root
    6256 6257 6258
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum039 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum039 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum040 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum040 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum041 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum041 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6258, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134679) =
      [(6256, 2), (6257, 2), (6258, 2)])

/-- Fully split scalar CSR row 134680, above 63097. -/
theorem row_134680 : ordinaryPi (FullData.A.row (134680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63097) := ⟨Elkies28.K28R031.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134680 : Fin 149155) 63097
    Elkies28.K28R031.datum046.translatedRoot Elkies28.K28R031.datum047.translatedRoot Elkies28.K28R031.datum048.translatedRoot
    Elkies28.K28R031.datum046.exponent Elkies28.K28R031.datum047.exponent Elkies28.K28R031.datum048.exponent
    Elkies28.K28R031.datum046.root Elkies28.K28R031.datum047.root Elkies28.K28R031.datum048.root
    6263 6264 6265
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum046 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum046 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum047 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum047 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum048 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum048 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6265, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134680) =
      [(6263, 2), (6264, 2), (6265, 2)])

/-- Fully split scalar CSR row 134681, above 63103. -/
theorem row_134681 : ordinaryPi (FullData.A.row (134681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63103) := ⟨Elkies28.K28R031.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134681 : Fin 149155) 63103
    Elkies28.K28R031.datum049.translatedRoot Elkies28.K28R031.datum050.translatedRoot Elkies28.K28R031.datum051.translatedRoot
    Elkies28.K28R031.datum049.exponent Elkies28.K28R031.datum050.exponent Elkies28.K28R031.datum051.exponent
    Elkies28.K28R031.datum049.root Elkies28.K28R031.datum050.root Elkies28.K28R031.datum051.root
    6266 6267 6268
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum049 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum049 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum050 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum050 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum051 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum051 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6268, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134681) =
      [(6266, 2), (6267, 2), (6268, 2)])

/-- Fully split scalar CSR row 134682, above 63113. -/
theorem row_134682 : ordinaryPi (FullData.A.row (134682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63113) := ⟨Elkies28.K28R031.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134682 : Fin 149155) 63113
    Elkies28.K28R031.datum052.translatedRoot Elkies28.K28R031.datum053.translatedRoot Elkies28.K28R031.datum054.translatedRoot
    Elkies28.K28R031.datum052.exponent Elkies28.K28R031.datum053.exponent Elkies28.K28R031.datum054.exponent
    Elkies28.K28R031.datum052.root Elkies28.K28R031.datum053.root Elkies28.K28R031.datum054.root
    6269 6270 6271
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum052 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum052 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum053 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum053 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum054 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum054 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6271, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134682) =
      [(6269, 2), (6270, 2), (6271, 2)])

/-- Fully split scalar CSR row 134683, above 63277. -/
theorem row_134683 : ordinaryPi (FullData.A.row (134683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63277) := ⟨Elkies28.K28R031.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134683 : Fin 149155) 63277
    Elkies28.K28R031.datum062.translatedRoot Elkies28.K28R031.datum063.translatedRoot Elkies28.K28R031.datum064.translatedRoot
    Elkies28.K28R031.datum062.exponent Elkies28.K28R031.datum063.exponent Elkies28.K28R031.datum064.exponent
    Elkies28.K28R031.datum062.root Elkies28.K28R031.datum063.root Elkies28.K28R031.datum064.root
    6279 6280 6281
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum062 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum062 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum063 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum063 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum064 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum064 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6281, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134683) =
      [(6279, 2), (6280, 2), (6281, 2)])

/-- Fully split scalar CSR row 134684, above 63313. -/
theorem row_134684 : ordinaryPi (FullData.A.row (134684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63313) := ⟨Elkies28.K28R031.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134684 : Fin 149155) 63313
    Elkies28.K28R031.datum068.translatedRoot Elkies28.K28R031.datum069.translatedRoot Elkies28.K28R031.datum070.translatedRoot
    Elkies28.K28R031.datum068.exponent Elkies28.K28R031.datum069.exponent Elkies28.K28R031.datum070.exponent
    Elkies28.K28R031.datum068.root Elkies28.K28R031.datum069.root Elkies28.K28R031.datum070.root
    6285 6286 6287
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum068 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum068 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum069 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum069 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum070 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum070 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6287, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134684) =
      [(6285, 2), (6286, 2), (6287, 2)])

/-- Fully split scalar CSR row 134685, above 63443. -/
theorem row_134685 : ordinaryPi (FullData.A.row (134685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63443) := ⟨Elkies28.K28R031.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134685 : Fin 149155) 63443
    Elkies28.K28R031.datum080.translatedRoot Elkies28.K28R031.datum081.translatedRoot Elkies28.K28R031.datum082.translatedRoot
    Elkies28.K28R031.datum080.exponent Elkies28.K28R031.datum081.exponent Elkies28.K28R031.datum082.exponent
    Elkies28.K28R031.datum080.root Elkies28.K28R031.datum081.root Elkies28.K28R031.datum082.root
    6297 6298 6299
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum080 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum080 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum081 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum081 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum082 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum082 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6299, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134685) =
      [(6297, 2), (6298, 2), (6299, 2)])

/-- Fully split scalar CSR row 134686, above 63559. -/
theorem row_134686 : ordinaryPi (FullData.A.row (134686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63559) := ⟨Elkies28.K28R031.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134686 : Fin 149155) 63559
    Elkies28.K28R031.datum088.translatedRoot Elkies28.K28R031.datum089.translatedRoot Elkies28.K28R031.datum090.translatedRoot
    Elkies28.K28R031.datum088.exponent Elkies28.K28R031.datum089.exponent Elkies28.K28R031.datum090.exponent
    Elkies28.K28R031.datum088.root Elkies28.K28R031.datum089.root Elkies28.K28R031.datum090.root
    6305 6306 6307
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum088 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum088 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum089 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum089 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum090 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum090 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6307, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134686) =
      [(6305, 2), (6306, 2), (6307, 2)])

/-- Fully split scalar CSR row 134687, above 63577. -/
theorem row_134687 : ordinaryPi (FullData.A.row (134687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63577) := ⟨Elkies28.K28R031.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134687 : Fin 149155) 63577
    Elkies28.K28R031.datum091.translatedRoot Elkies28.K28R031.datum092.translatedRoot Elkies28.K28R031.datum093.translatedRoot
    Elkies28.K28R031.datum091.exponent Elkies28.K28R031.datum092.exponent Elkies28.K28R031.datum093.exponent
    Elkies28.K28R031.datum091.root Elkies28.K28R031.datum092.root Elkies28.K28R031.datum093.root
    6308 6309 6310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum091 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum091 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum092 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum092 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum093 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum093 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134687) =
      [(6308, 2), (6309, 2), (6310, 2)])

/-- Fully split scalar CSR row 134688, above 63611. -/
theorem row_134688 : ordinaryPi (FullData.A.row (134688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63611) := ⟨Elkies28.K28R031.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134688 : Fin 149155) 63611
    Elkies28.K28R031.datum096.translatedRoot Elkies28.K28R031.datum097.translatedRoot Elkies28.K28R031.datum098.translatedRoot
    Elkies28.K28R031.datum096.exponent Elkies28.K28R031.datum097.exponent Elkies28.K28R031.datum098.exponent
    Elkies28.K28R031.datum096.root Elkies28.K28R031.datum097.root Elkies28.K28R031.datum098.root
    6313 6314 6315
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum096 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum096 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum097 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum097 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum098 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum098 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6315, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134688) =
      [(6313, 2), (6314, 2), (6315, 2)])

/-- Fully split scalar CSR row 134689, above 63691. -/
theorem row_134689 : ordinaryPi (FullData.A.row (134689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63691) := ⟨Elkies28.K28R031.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134689 : Fin 149155) 63691
    Elkies28.K28R031.datum104.translatedRoot Elkies28.K28R031.datum105.translatedRoot Elkies28.K28R031.datum106.translatedRoot
    Elkies28.K28R031.datum104.exponent Elkies28.K28R031.datum105.exponent Elkies28.K28R031.datum106.exponent
    Elkies28.K28R031.datum104.root Elkies28.K28R031.datum105.root Elkies28.K28R031.datum106.root
    6321 6322 6323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum104 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum104 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum105 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum105 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum106 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum106 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134689) =
      [(6321, 2), (6322, 2), (6323, 2)])

/-- Fully split scalar CSR row 134690, above 63719. -/
theorem row_134690 : ordinaryPi (FullData.A.row (134690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63719) := ⟨Elkies28.K28R031.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134690 : Fin 149155) 63719
    Elkies28.K28R031.datum109.translatedRoot Elkies28.K28R031.datum110.translatedRoot Elkies28.K28R031.datum111.translatedRoot
    Elkies28.K28R031.datum109.exponent Elkies28.K28R031.datum110.exponent Elkies28.K28R031.datum111.exponent
    Elkies28.K28R031.datum109.root Elkies28.K28R031.datum110.root Elkies28.K28R031.datum111.root
    6326 6327 6328
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum109 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum109 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum110 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum110 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum111 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum111 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6328, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134690) =
      [(6326, 2), (6327, 2), (6328, 2)])

/-- Fully split scalar CSR row 134691, above 63737. -/
theorem row_134691 : ordinaryPi (FullData.A.row (134691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63737) := ⟨Elkies28.K28R031.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134691 : Fin 149155) 63737
    Elkies28.K28R031.datum112.translatedRoot Elkies28.K28R031.datum113.translatedRoot Elkies28.K28R031.datum114.translatedRoot
    Elkies28.K28R031.datum112.exponent Elkies28.K28R031.datum113.exponent Elkies28.K28R031.datum114.exponent
    Elkies28.K28R031.datum112.root Elkies28.K28R031.datum113.root Elkies28.K28R031.datum114.root
    6329 6330 6331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum112 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum112 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum113 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum113 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum114 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum114 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134691) =
      [(6329, 2), (6330, 2), (6331, 2)])

/-- Fully split scalar CSR row 134692, above 63793. -/
theorem row_134692 : ordinaryPi (FullData.A.row (134692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63793) := ⟨Elkies28.K28R031.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134692 : Fin 149155) 63793
    Elkies28.K28R031.datum118.translatedRoot Elkies28.K28R031.datum119.translatedRoot Elkies28.K28R031.datum120.translatedRoot
    Elkies28.K28R031.datum118.exponent Elkies28.K28R031.datum119.exponent Elkies28.K28R031.datum120.exponent
    Elkies28.K28R031.datum118.root Elkies28.K28R031.datum119.root Elkies28.K28R031.datum120.root
    6335 6336 6337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum118 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum118 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum119 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum119 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum120 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum120 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134692) =
      [(6335, 2), (6336, 2), (6337, 2)])

/-- Fully split scalar CSR row 134693, above 63823. -/
theorem row_134693 : ordinaryPi (FullData.A.row (134693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63823) := ⟨Elkies28.K28R031.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134693 : Fin 149155) 63823
    Elkies28.K28R031.datum122.translatedRoot Elkies28.K28R031.datum123.translatedRoot Elkies28.K28R031.datum124.translatedRoot
    Elkies28.K28R031.datum122.exponent Elkies28.K28R031.datum123.exponent Elkies28.K28R031.datum124.exponent
    Elkies28.K28R031.datum122.root Elkies28.K28R031.datum123.root Elkies28.K28R031.datum124.root
    6339 6340 6341
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum122 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum122 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum123 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum123 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum124 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum124 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6341, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134693) =
      [(6339, 2), (6340, 2), (6341, 2)])

/-- Fully split scalar CSR row 134694, above 63857. -/
theorem row_134694 : ordinaryPi (FullData.A.row (134694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63857) := ⟨Elkies28.K28R031.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134694 : Fin 149155) 63857
    Elkies28.K28R031.datum127.translatedRoot Elkies28.K28R031.datum128.translatedRoot Elkies28.K28R031.datum129.translatedRoot
    Elkies28.K28R031.datum127.exponent Elkies28.K28R031.datum128.exponent Elkies28.K28R031.datum129.exponent
    Elkies28.K28R031.datum127.root Elkies28.K28R031.datum128.root Elkies28.K28R031.datum129.root
    6344 6345 6346
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum127 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum127 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum128 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum128 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum129 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum129 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6346, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134694) =
      [(6344, 2), (6345, 2), (6346, 2)])

/-- Fully split scalar CSR row 134695, above 63863. -/
theorem row_134695 : ordinaryPi (FullData.A.row (134695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63863) := ⟨Elkies28.K28R031.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134695 : Fin 149155) 63863
    Elkies28.K28R031.datum130.translatedRoot Elkies28.K28R031.datum131.translatedRoot Elkies28.K28R031.datum132.translatedRoot
    Elkies28.K28R031.datum130.exponent Elkies28.K28R031.datum131.exponent Elkies28.K28R031.datum132.exponent
    Elkies28.K28R031.datum130.root Elkies28.K28R031.datum131.root Elkies28.K28R031.datum132.root
    6347 6348 6349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum130 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum130 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum131 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum131 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum132 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum132 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134695) =
      [(6347, 2), (6348, 2), (6349, 2)])

/-- Fully split scalar CSR row 134696, above 63901. -/
theorem row_134696 : ordinaryPi (FullData.A.row (134696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63901) := ⟨Elkies28.K28R031.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134696 : Fin 149155) 63901
    Elkies28.K28R031.datum133.translatedRoot Elkies28.K28R031.datum134.translatedRoot Elkies28.K28R031.datum135.translatedRoot
    Elkies28.K28R031.datum133.exponent Elkies28.K28R031.datum134.exponent Elkies28.K28R031.datum135.exponent
    Elkies28.K28R031.datum133.root Elkies28.K28R031.datum134.root Elkies28.K28R031.datum135.root
    6350 6351 6352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum133 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum133 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum134 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum134 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum135 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum135 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134696) =
      [(6350, 2), (6351, 2), (6352, 2)])

/-- Fully split scalar CSR row 134697, above 63949. -/
theorem row_134697 : ordinaryPi (FullData.A.row (134697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 63949) := ⟨Elkies28.K28R031.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134697 : Fin 149155) 63949
    Elkies28.K28R031.datum139.translatedRoot Elkies28.K28R031.datum140.translatedRoot Elkies28.K28R031.datum141.translatedRoot
    Elkies28.K28R031.datum139.exponent Elkies28.K28R031.datum140.exponent Elkies28.K28R031.datum141.exponent
    Elkies28.K28R031.datum139.root Elkies28.K28R031.datum140.root Elkies28.K28R031.datum141.root
    6356 6357 6358
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum139 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum139 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum140 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum140 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum141 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum141 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6358, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134697) =
      [(6356, 2), (6357, 2), (6358, 2)])

/-- Fully split scalar CSR row 134698, above 64151. -/
theorem row_134698 : ordinaryPi (FullData.A.row (134698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64151) := ⟨Elkies28.K28R031.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134698 : Fin 149155) 64151
    Elkies28.K28R031.datum154.translatedRoot Elkies28.K28R031.datum155.translatedRoot Elkies28.K28R031.datum156.translatedRoot
    Elkies28.K28R031.datum154.exponent Elkies28.K28R031.datum155.exponent Elkies28.K28R031.datum156.exponent
    Elkies28.K28R031.datum154.root Elkies28.K28R031.datum155.root Elkies28.K28R031.datum156.root
    6371 6372 6373
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum154 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum154 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum155 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum155 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum156 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum156 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6373, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134698) =
      [(6371, 2), (6372, 2), (6373, 2)])

/-- Fully split scalar CSR row 134699, above 64217. -/
theorem row_134699 : ordinaryPi (FullData.A.row (134699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64217) := ⟨Elkies28.K28R031.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134699 : Fin 149155) 64217
    Elkies28.K28R031.datum160.translatedRoot Elkies28.K28R031.datum161.translatedRoot Elkies28.K28R031.datum162.translatedRoot
    Elkies28.K28R031.datum160.exponent Elkies28.K28R031.datum161.exponent Elkies28.K28R031.datum162.exponent
    Elkies28.K28R031.datum160.root Elkies28.K28R031.datum161.root Elkies28.K28R031.datum162.root
    6377 6378 6379
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum160 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum160 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum161 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum161 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum162 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum162 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6379, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134699) =
      [(6377, 2), (6378, 2), (6379, 2)])

/-- Fully split scalar CSR row 134700, above 64279. -/
theorem row_134700 : ordinaryPi (FullData.A.row (134700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64279) := ⟨Elkies28.K28R031.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134700 : Fin 149155) 64279
    Elkies28.K28R031.datum164.translatedRoot Elkies28.K28R031.datum165.translatedRoot Elkies28.K28R031.datum166.translatedRoot
    Elkies28.K28R031.datum164.exponent Elkies28.K28R031.datum165.exponent Elkies28.K28R031.datum166.exponent
    Elkies28.K28R031.datum164.root Elkies28.K28R031.datum165.root Elkies28.K28R031.datum166.root
    6381 6382 6383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum164 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum164 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum165 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum165 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum166 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum166 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134700) =
      [(6381, 2), (6382, 2), (6383, 2)])

/-- Fully split scalar CSR row 134701, above 64303. -/
theorem row_134701 : ordinaryPi (FullData.A.row (134701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64303) := ⟨Elkies28.K28R031.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134701 : Fin 149155) 64303
    Elkies28.K28R031.datum168.translatedRoot Elkies28.K28R031.datum169.translatedRoot Elkies28.K28R031.datum170.translatedRoot
    Elkies28.K28R031.datum168.exponent Elkies28.K28R031.datum169.exponent Elkies28.K28R031.datum170.exponent
    Elkies28.K28R031.datum168.root Elkies28.K28R031.datum169.root Elkies28.K28R031.datum170.root
    6385 6386 6387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum168 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum168 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum169 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum169 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum170 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum170 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134701) =
      [(6385, 2), (6386, 2), (6387, 2)])

/-- Fully split scalar CSR row 134702, above 64333. -/
theorem row_134702 : ordinaryPi (FullData.A.row (134702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64333) := ⟨Elkies28.K28R031.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134702 : Fin 149155) 64333
    Elkies28.K28R031.datum173.translatedRoot Elkies28.K28R031.datum174.translatedRoot Elkies28.K28R031.datum175.translatedRoot
    Elkies28.K28R031.datum173.exponent Elkies28.K28R031.datum174.exponent Elkies28.K28R031.datum175.exponent
    Elkies28.K28R031.datum173.root Elkies28.K28R031.datum174.root Elkies28.K28R031.datum175.root
    6390 6391 6392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum173 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum173 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum174 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum174 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum175 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum175 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134702) =
      [(6390, 2), (6391, 2), (6392, 2)])

/-- Fully split scalar CSR row 134703, above 64373. -/
theorem row_134703 : ordinaryPi (FullData.A.row (134703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64373) := ⟨Elkies28.K28R031.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134703 : Fin 149155) 64373
    Elkies28.K28R031.datum176.translatedRoot Elkies28.K28R031.datum177.translatedRoot Elkies28.K28R031.datum178.translatedRoot
    Elkies28.K28R031.datum176.exponent Elkies28.K28R031.datum177.exponent Elkies28.K28R031.datum178.exponent
    Elkies28.K28R031.datum176.root Elkies28.K28R031.datum177.root Elkies28.K28R031.datum178.root
    6393 6394 6395
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum176 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum176 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum177 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum177 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum178 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum178 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6395, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134703) =
      [(6393, 2), (6394, 2), (6395, 2)])

/-- Fully split scalar CSR row 134704, above 64433. -/
theorem row_134704 : ordinaryPi (FullData.A.row (134704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64433) := ⟨Elkies28.K28R031.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134704 : Fin 149155) 64433
    Elkies28.K28R031.datum182.translatedRoot Elkies28.K28R031.datum183.translatedRoot Elkies28.K28R031.datum184.translatedRoot
    Elkies28.K28R031.datum182.exponent Elkies28.K28R031.datum183.exponent Elkies28.K28R031.datum184.exponent
    Elkies28.K28R031.datum182.root Elkies28.K28R031.datum183.root Elkies28.K28R031.datum184.root
    6399 6400 6401
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum182 ∈ Elkies28.K28C031.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum182 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum183 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum183 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum184 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum184 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6401, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134704) =
      [(6399, 2), (6400, 2), (6401, 2)])

/-- Fully split scalar CSR row 134705, above 64439. -/
theorem row_134705 : ordinaryPi (FullData.A.row (134705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64439) := ⟨Elkies28.K28R031.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134705 : Fin 149155) 64439
    Elkies28.K28R031.datum185.translatedRoot Elkies28.K28R031.datum186.translatedRoot Elkies28.K28R031.datum187.translatedRoot
    Elkies28.K28R031.datum185.exponent Elkies28.K28R031.datum186.exponent Elkies28.K28R031.datum187.exponent
    Elkies28.K28R031.datum185.root Elkies28.K28R031.datum186.root Elkies28.K28R031.datum187.root
    6402 6403 6404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum185 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum185 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum186 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum186 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum187 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum187 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134705) =
      [(6402, 2), (6403, 2), (6404, 2)])

/-- Fully split scalar CSR row 134706, above 64483. -/
theorem row_134706 : ordinaryPi (FullData.A.row (134706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64483) := ⟨Elkies28.K28R031.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134706 : Fin 149155) 64483
    Elkies28.K28R031.datum190.translatedRoot Elkies28.K28R031.datum191.translatedRoot Elkies28.K28R031.datum192.translatedRoot
    Elkies28.K28R031.datum190.exponent Elkies28.K28R031.datum191.exponent Elkies28.K28R031.datum192.exponent
    Elkies28.K28R031.datum190.root Elkies28.K28R031.datum191.root Elkies28.K28R031.datum192.root
    6407 6408 6409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum190 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum190 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum191 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum191 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum192 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum192 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134706) =
      [(6407, 2), (6408, 2), (6409, 2)])

/-- Fully split scalar CSR row 134707, above 64613. -/
theorem row_134707 : ordinaryPi (FullData.A.row (134707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64613) := ⟨Elkies28.K28R032.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134707 : Fin 149155) 64613
    Elkies28.K28R032.datum000.translatedRoot Elkies28.K28R032.datum001.translatedRoot Elkies28.K28R032.datum002.translatedRoot
    Elkies28.K28R032.datum000.exponent Elkies28.K28R032.datum001.exponent Elkies28.K28R032.datum002.exponent
    Elkies28.K28R032.datum000.root Elkies28.K28R032.datum001.root Elkies28.K28R032.datum002.root
    6417 6418 6419
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum000 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum000 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum001 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum001 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum002 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum002 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6419, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134707) =
      [(6417, 2), (6418, 2), (6419, 2)])

/-- Fully split scalar CSR row 134708, above 64621. -/
theorem row_134708 : ordinaryPi (FullData.A.row (134708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64621) := ⟨Elkies28.K28R032.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134708 : Fin 149155) 64621
    Elkies28.K28R032.datum003.translatedRoot Elkies28.K28R032.datum004.translatedRoot Elkies28.K28R032.datum005.translatedRoot
    Elkies28.K28R032.datum003.exponent Elkies28.K28R032.datum004.exponent Elkies28.K28R032.datum005.exponent
    Elkies28.K28R032.datum003.root Elkies28.K28R032.datum004.root Elkies28.K28R032.datum005.root
    6420 6421 6422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum003 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum003 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum004 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum004 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum005 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum005 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134708) =
      [(6420, 2), (6421, 2), (6422, 2)])

/-- Fully split scalar CSR row 134709, above 64627. -/
theorem row_134709 : ordinaryPi (FullData.A.row (134709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64627) := ⟨Elkies28.K28R032.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134709 : Fin 149155) 64627
    Elkies28.K28R032.datum006.translatedRoot Elkies28.K28R032.datum007.translatedRoot Elkies28.K28R032.datum008.translatedRoot
    Elkies28.K28R032.datum006.exponent Elkies28.K28R032.datum007.exponent Elkies28.K28R032.datum008.exponent
    Elkies28.K28R032.datum006.root Elkies28.K28R032.datum007.root Elkies28.K28R032.datum008.root
    6423 6424 6425
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum006 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum006 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum007 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum007 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum008 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum008 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6425, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134709) =
      [(6423, 2), (6424, 2), (6425, 2)])

/-- Fully split scalar CSR row 134710, above 64633. -/
theorem row_134710 : ordinaryPi (FullData.A.row (134710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64633) := ⟨Elkies28.K28R032.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134710 : Fin 149155) 64633
    Elkies28.K28R032.datum009.translatedRoot Elkies28.K28R032.datum010.translatedRoot Elkies28.K28R032.datum011.translatedRoot
    Elkies28.K28R032.datum009.exponent Elkies28.K28R032.datum010.exponent Elkies28.K28R032.datum011.exponent
    Elkies28.K28R032.datum009.root Elkies28.K28R032.datum010.root Elkies28.K28R032.datum011.root
    6426 6427 6428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum009 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum009 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum010 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum010 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum011 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum011 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134710) =
      [(6426, 2), (6427, 2), (6428, 2)])

/-- Fully split scalar CSR row 134711, above 64709. -/
theorem row_134711 : ordinaryPi (FullData.A.row (134711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64709) := ⟨Elkies28.K28R032.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134711 : Fin 149155) 64709
    Elkies28.K28R032.datum015.translatedRoot Elkies28.K28R032.datum016.translatedRoot Elkies28.K28R032.datum017.translatedRoot
    Elkies28.K28R032.datum015.exponent Elkies28.K28R032.datum016.exponent Elkies28.K28R032.datum017.exponent
    Elkies28.K28R032.datum015.root Elkies28.K28R032.datum016.root Elkies28.K28R032.datum017.root
    6432 6433 6434
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum015 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum015 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum016 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum016 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum017 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum017 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6434, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134711) =
      [(6432, 2), (6433, 2), (6434, 2)])

/-- Fully split scalar CSR row 134712, above 64717. -/
theorem row_134712 : ordinaryPi (FullData.A.row (134712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64717) := ⟨Elkies28.K28R032.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134712 : Fin 149155) 64717
    Elkies28.K28R032.datum018.translatedRoot Elkies28.K28R032.datum019.translatedRoot Elkies28.K28R032.datum020.translatedRoot
    Elkies28.K28R032.datum018.exponent Elkies28.K28R032.datum019.exponent Elkies28.K28R032.datum020.exponent
    Elkies28.K28R032.datum018.root Elkies28.K28R032.datum019.root Elkies28.K28R032.datum020.root
    6435 6436 6437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum018 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum018 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum019 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum019 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum020 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum020 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134712) =
      [(6435, 2), (6436, 2), (6437, 2)])

/-- Fully split scalar CSR row 134713, above 64877. -/
theorem row_134713 : ordinaryPi (FullData.A.row (134713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64877) := ⟨Elkies28.K28R032.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134713 : Fin 149155) 64877
    Elkies28.K28R032.datum026.translatedRoot Elkies28.K28R032.datum027.translatedRoot Elkies28.K28R032.datum028.translatedRoot
    Elkies28.K28R032.datum026.exponent Elkies28.K28R032.datum027.exponent Elkies28.K28R032.datum028.exponent
    Elkies28.K28R032.datum026.root Elkies28.K28R032.datum027.root Elkies28.K28R032.datum028.root
    6443 6444 6445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum026 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum026 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum027 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum027 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum028 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum028 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134713) =
      [(6443, 2), (6444, 2), (6445, 2)])

/-- Fully split scalar CSR row 134714, above 64879. -/
theorem row_134714 : ordinaryPi (FullData.A.row (134714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64879) := ⟨Elkies28.K28R032.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134714 : Fin 149155) 64879
    Elkies28.K28R032.datum029.translatedRoot Elkies28.K28R032.datum030.translatedRoot Elkies28.K28R032.datum031.translatedRoot
    Elkies28.K28R032.datum029.exponent Elkies28.K28R032.datum030.exponent Elkies28.K28R032.datum031.exponent
    Elkies28.K28R032.datum029.root Elkies28.K28R032.datum030.root Elkies28.K28R032.datum031.root
    6446 6447 6448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum029 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum029 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum030 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum030 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum031 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum031 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134714) =
      [(6446, 2), (6447, 2), (6448, 2)])

/-- Fully split scalar CSR row 134715, above 64921. -/
theorem row_134715 : ordinaryPi (FullData.A.row (134715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64921) := ⟨Elkies28.K28R032.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134715 : Fin 149155) 64921
    Elkies28.K28R032.datum034.translatedRoot Elkies28.K28R032.datum035.translatedRoot Elkies28.K28R032.datum036.translatedRoot
    Elkies28.K28R032.datum034.exponent Elkies28.K28R032.datum035.exponent Elkies28.K28R032.datum036.exponent
    Elkies28.K28R032.datum034.root Elkies28.K28R032.datum035.root Elkies28.K28R032.datum036.root
    6451 6452 6453
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum034 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum034 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum035 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum035 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum036 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum036 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6453, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134715) =
      [(6451, 2), (6452, 2), (6453, 2)])

/-- Fully split scalar CSR row 134716, above 64997. -/
theorem row_134716 : ordinaryPi (FullData.A.row (134716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 64997) := ⟨Elkies28.K28R032.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134716 : Fin 149155) 64997
    Elkies28.K28R032.datum038.translatedRoot Elkies28.K28R032.datum039.translatedRoot Elkies28.K28R032.datum040.translatedRoot
    Elkies28.K28R032.datum038.exponent Elkies28.K28R032.datum039.exponent Elkies28.K28R032.datum040.exponent
    Elkies28.K28R032.datum038.root Elkies28.K28R032.datum039.root Elkies28.K28R032.datum040.root
    6455 6456 6457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum038 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum038 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum039 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum039 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum040 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum040 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134716) =
      [(6455, 2), (6456, 2), (6457, 2)])

/-- Fully split scalar CSR row 134717, above 65123. -/
theorem row_134717 : ordinaryPi (FullData.A.row (134717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 65123) := ⟨Elkies28.K28R032.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134717 : Fin 149155) 65123
    Elkies28.K28R032.datum048.translatedRoot Elkies28.K28R032.datum049.translatedRoot Elkies28.K28R032.datum050.translatedRoot
    Elkies28.K28R032.datum048.exponent Elkies28.K28R032.datum049.exponent Elkies28.K28R032.datum050.exponent
    Elkies28.K28R032.datum048.root Elkies28.K28R032.datum049.root Elkies28.K28R032.datum050.root
    6465 6466 6467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum048 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum048 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum049 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum049 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum050 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum050 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134717) =
      [(6465, 2), (6466, 2), (6467, 2)])

/-- Fully split scalar CSR row 134718, above 65141. -/
theorem row_134718 : ordinaryPi (FullData.A.row (134718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 65141) := ⟨Elkies28.K28R032.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134718 : Fin 149155) 65141
    Elkies28.K28R032.datum052.translatedRoot Elkies28.K28R032.datum053.translatedRoot Elkies28.K28R032.datum054.translatedRoot
    Elkies28.K28R032.datum052.exponent Elkies28.K28R032.datum053.exponent Elkies28.K28R032.datum054.exponent
    Elkies28.K28R032.datum052.root Elkies28.K28R032.datum053.root Elkies28.K28R032.datum054.root
    6469 6470 6471
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum052 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum052 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum053 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum053 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum054 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum054 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6471, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134718) =
      [(6469, 2), (6470, 2), (6471, 2)])

/-- Fully split scalar CSR row 134719, above 65183. -/
theorem row_134719 : ordinaryPi (FullData.A.row (134719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 65183) := ⟨Elkies28.K28R032.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134719 : Fin 149155) 65183
    Elkies28.K28R032.datum060.translatedRoot Elkies28.K28R032.datum061.translatedRoot Elkies28.K28R032.datum062.translatedRoot
    Elkies28.K28R032.datum060.exponent Elkies28.K28R032.datum061.exponent Elkies28.K28R032.datum062.exponent
    Elkies28.K28R032.datum060.root Elkies28.K28R032.datum061.root Elkies28.K28R032.datum062.root
    6477 6478 6479
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum060 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum060 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum061 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum061 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum062 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum062 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6479, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134719) =
      [(6477, 2), (6478, 2), (6479, 2)])

/-- Fully split scalar CSR row 134720, above 65267. -/
theorem row_134720 : ordinaryPi (FullData.A.row (134720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 65267) := ⟨Elkies28.K28R032.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134720 : Fin 149155) 65267
    Elkies28.K28R032.datum065.translatedRoot Elkies28.K28R032.datum066.translatedRoot Elkies28.K28R032.datum067.translatedRoot
    Elkies28.K28R032.datum065.exponent Elkies28.K28R032.datum066.exponent Elkies28.K28R032.datum067.exponent
    Elkies28.K28R032.datum065.root Elkies28.K28R032.datum066.root Elkies28.K28R032.datum067.root
    6482 6483 6484
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum065 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum065 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum066 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum066 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum067 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum067 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6484, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134720) =
      [(6482, 2), (6483, 2), (6484, 2)])

/-- Fully split scalar CSR row 134721, above 65521. -/
theorem row_134721 : ordinaryPi (FullData.A.row (134721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 65521) := ⟨Elkies28.K28R032.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134721 : Fin 149155) 65521
    Elkies28.K28R032.datum080.translatedRoot Elkies28.K28R032.datum081.translatedRoot Elkies28.K28R032.datum082.translatedRoot
    Elkies28.K28R032.datum080.exponent Elkies28.K28R032.datum081.exponent Elkies28.K28R032.datum082.exponent
    Elkies28.K28R032.datum080.root Elkies28.K28R032.datum081.root Elkies28.K28R032.datum082.root
    6497 6498 6499
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum080 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum080 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum081 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum081 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum082 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum082 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6499, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134721) =
      [(6497, 2), (6498, 2), (6499, 2)])

/-- Fully split scalar CSR row 134722, above 65563. -/
theorem row_134722 : ordinaryPi (FullData.A.row (134722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 65563) := ⟨Elkies28.K28R032.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134722 : Fin 149155) 65563
    Elkies28.K28R032.datum085.translatedRoot Elkies28.K28R032.datum086.translatedRoot Elkies28.K28R032.datum087.translatedRoot
    Elkies28.K28R032.datum085.exponent Elkies28.K28R032.datum086.exponent Elkies28.K28R032.datum087.exponent
    Elkies28.K28R032.datum085.root Elkies28.K28R032.datum086.root Elkies28.K28R032.datum087.root
    6502 6503 6504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum085 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum085 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum086 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum086 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum087 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum087 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134722) =
      [(6502, 2), (6503, 2), (6504, 2)])

/-- Fully split scalar CSR row 134723, above 65579. -/
theorem row_134723 : ordinaryPi (FullData.A.row (134723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 65579) := ⟨Elkies28.K28R032.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134723 : Fin 149155) 65579
    Elkies28.K28R032.datum088.translatedRoot Elkies28.K28R032.datum089.translatedRoot Elkies28.K28R032.datum090.translatedRoot
    Elkies28.K28R032.datum088.exponent Elkies28.K28R032.datum089.exponent Elkies28.K28R032.datum090.exponent
    Elkies28.K28R032.datum088.root Elkies28.K28R032.datum089.root Elkies28.K28R032.datum090.root
    6505 6506 6507
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum088 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum088 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum089 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum089 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum090 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum090 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6507, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134723) =
      [(6505, 2), (6506, 2), (6507, 2)])

/-- Fully split scalar CSR row 134724, above 65587. -/
theorem row_134724 : ordinaryPi (FullData.A.row (134724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 65587) := ⟨Elkies28.K28R032.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134724 : Fin 149155) 65587
    Elkies28.K28R032.datum091.translatedRoot Elkies28.K28R032.datum092.translatedRoot Elkies28.K28R032.datum093.translatedRoot
    Elkies28.K28R032.datum091.exponent Elkies28.K28R032.datum092.exponent Elkies28.K28R032.datum093.exponent
    Elkies28.K28R032.datum091.root Elkies28.K28R032.datum092.root Elkies28.K28R032.datum093.root
    6508 6509 6510
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum091 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum091 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum092 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum092 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum093 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum093 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6510, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134724) =
      [(6508, 2), (6509, 2), (6510, 2)])

/-- Fully split scalar CSR row 134725, above 65699. -/
theorem row_134725 : ordinaryPi (FullData.A.row (134725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 65699) := ⟨Elkies28.K28R032.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134725 : Fin 149155) 65699
    Elkies28.K28R032.datum101.translatedRoot Elkies28.K28R032.datum102.translatedRoot Elkies28.K28R032.datum103.translatedRoot
    Elkies28.K28R032.datum101.exponent Elkies28.K28R032.datum102.exponent Elkies28.K28R032.datum103.exponent
    Elkies28.K28R032.datum101.root Elkies28.K28R032.datum102.root Elkies28.K28R032.datum103.root
    6518 6519 6520
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum101 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum101 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum102 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum102 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum103 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum103 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6520, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134725) =
      [(6518, 2), (6519, 2), (6520, 2)])

/-- Fully split scalar CSR row 134726, above 65927. -/
theorem row_134726 : ordinaryPi (FullData.A.row (134726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 65927) := ⟨Elkies28.K28R032.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134726 : Fin 149155) 65927
    Elkies28.K28R032.datum116.translatedRoot Elkies28.K28R032.datum117.translatedRoot Elkies28.K28R032.datum118.translatedRoot
    Elkies28.K28R032.datum116.exponent Elkies28.K28R032.datum117.exponent Elkies28.K28R032.datum118.exponent
    Elkies28.K28R032.datum116.root Elkies28.K28R032.datum117.root Elkies28.K28R032.datum118.root
    6533 6534 6535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum116 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum116 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum117 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum117 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum118 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum118 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134726) =
      [(6533, 2), (6534, 2), (6535, 2)])

/-- Fully split scalar CSR row 134727, above 66089. -/
theorem row_134727 : ordinaryPi (FullData.A.row (134727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 66089) := ⟨Elkies28.K28R032.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134727 : Fin 149155) 66089
    Elkies28.K28R032.datum130.translatedRoot Elkies28.K28R032.datum131.translatedRoot Elkies28.K28R032.datum132.translatedRoot
    Elkies28.K28R032.datum130.exponent Elkies28.K28R032.datum131.exponent Elkies28.K28R032.datum132.exponent
    Elkies28.K28R032.datum130.root Elkies28.K28R032.datum131.root Elkies28.K28R032.datum132.root
    6547 6548 6549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum130 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum130 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum131 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum131 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum132 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum132 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134727) =
      [(6547, 2), (6548, 2), (6549, 2)])

/-- Fully split scalar CSR row 134728, above 66107. -/
theorem row_134728 : ordinaryPi (FullData.A.row (134728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 66107) := ⟨Elkies28.K28R032.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134728 : Fin 149155) 66107
    Elkies28.K28R032.datum134.translatedRoot Elkies28.K28R032.datum135.translatedRoot Elkies28.K28R032.datum136.translatedRoot
    Elkies28.K28R032.datum134.exponent Elkies28.K28R032.datum135.exponent Elkies28.K28R032.datum136.exponent
    Elkies28.K28R032.datum134.root Elkies28.K28R032.datum135.root Elkies28.K28R032.datum136.root
    6551 6552 6553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum134 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum134 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum135 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum135 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum136 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum136 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134728) =
      [(6551, 2), (6552, 2), (6553, 2)])

/-- Fully split scalar CSR row 134729, above 66173. -/
theorem row_134729 : ordinaryPi (FullData.A.row (134729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 66173) := ⟨Elkies28.K28R032.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134729 : Fin 149155) 66173
    Elkies28.K28R032.datum139.translatedRoot Elkies28.K28R032.datum140.translatedRoot Elkies28.K28R032.datum141.translatedRoot
    Elkies28.K28R032.datum139.exponent Elkies28.K28R032.datum140.exponent Elkies28.K28R032.datum141.exponent
    Elkies28.K28R032.datum139.root Elkies28.K28R032.datum140.root Elkies28.K28R032.datum141.root
    6556 6557 6558
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum139 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum139 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum140 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum140 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum141 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum141 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6558, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134729) =
      [(6556, 2), (6557, 2), (6558, 2)])

/-- Fully split scalar CSR row 134730, above 66191. -/
theorem row_134730 : ordinaryPi (FullData.A.row (134730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 66191) := ⟨Elkies28.K28R032.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134730 : Fin 149155) 66191
    Elkies28.K28R032.datum142.translatedRoot Elkies28.K28R032.datum143.translatedRoot Elkies28.K28R032.datum144.translatedRoot
    Elkies28.K28R032.datum142.exponent Elkies28.K28R032.datum143.exponent Elkies28.K28R032.datum144.exponent
    Elkies28.K28R032.datum142.root Elkies28.K28R032.datum143.root Elkies28.K28R032.datum144.root
    6559 6560 6561
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum142 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum142 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum143 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum143 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum144 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum144 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6561, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134730) =
      [(6559, 2), (6560, 2), (6561, 2)])

/-- Fully split scalar CSR row 134731, above 66301. -/
theorem row_134731 : ordinaryPi (FullData.A.row (134731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 66301) := ⟨Elkies28.K28R032.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134731 : Fin 149155) 66301
    Elkies28.K28R032.datum147.translatedRoot Elkies28.K28R032.datum148.translatedRoot Elkies28.K28R032.datum149.translatedRoot
    Elkies28.K28R032.datum147.exponent Elkies28.K28R032.datum148.exponent Elkies28.K28R032.datum149.exponent
    Elkies28.K28R032.datum147.root Elkies28.K28R032.datum148.root Elkies28.K28R032.datum149.root
    6564 6565 6566
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum147 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum147 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum148 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum148 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum149 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum149 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6566, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134731) =
      [(6564, 2), (6565, 2), (6566, 2)])

/-- Fully split scalar CSR row 134732, above 66343. -/
theorem row_134732 : ordinaryPi (FullData.A.row (134732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 66343) := ⟨Elkies28.K28R032.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134732 : Fin 149155) 66343
    Elkies28.K28R032.datum150.translatedRoot Elkies28.K28R032.datum151.translatedRoot Elkies28.K28R032.datum152.translatedRoot
    Elkies28.K28R032.datum150.exponent Elkies28.K28R032.datum151.exponent Elkies28.K28R032.datum152.exponent
    Elkies28.K28R032.datum150.root Elkies28.K28R032.datum151.root Elkies28.K28R032.datum152.root
    6567 6568 6569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum150 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum150 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum151 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum151 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum152 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum152 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134732) =
      [(6567, 2), (6568, 2), (6569, 2)])

/-- Fully split scalar CSR row 134733, above 66347. -/
theorem row_134733 : ordinaryPi (FullData.A.row (134733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 66347) := ⟨Elkies28.K28R032.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134733 : Fin 149155) 66347
    Elkies28.K28R032.datum153.translatedRoot Elkies28.K28R032.datum154.translatedRoot Elkies28.K28R032.datum155.translatedRoot
    Elkies28.K28R032.datum153.exponent Elkies28.K28R032.datum154.exponent Elkies28.K28R032.datum155.exponent
    Elkies28.K28R032.datum153.root Elkies28.K28R032.datum154.root Elkies28.K28R032.datum155.root
    6570 6571 6572
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum153 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum153 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum154 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum154 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum155 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum155 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6572, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134733) =
      [(6570, 2), (6571, 2), (6572, 2)])

/-- Fully split scalar CSR row 134734, above 66431. -/
theorem row_134734 : ordinaryPi (FullData.A.row (134734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 66431) := ⟨Elkies28.K28R032.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134734 : Fin 149155) 66431
    Elkies28.K28R032.datum159.translatedRoot Elkies28.K28R032.datum160.translatedRoot Elkies28.K28R032.datum161.translatedRoot
    Elkies28.K28R032.datum159.exponent Elkies28.K28R032.datum160.exponent Elkies28.K28R032.datum161.exponent
    Elkies28.K28R032.datum159.root Elkies28.K28R032.datum160.root Elkies28.K28R032.datum161.root
    6576 6577 6578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum159 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum159 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum160 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum160 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum161 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum161 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134734) =
      [(6576, 2), (6577, 2), (6578, 2)])

/-- Fully split scalar CSR row 134735, above 66541. -/
theorem row_134735 : ordinaryPi (FullData.A.row (134735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 66541) := ⟨Elkies28.K28R032.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134735 : Fin 149155) 66541
    Elkies28.K28R032.datum167.translatedRoot Elkies28.K28R032.datum168.translatedRoot Elkies28.K28R032.datum169.translatedRoot
    Elkies28.K28R032.datum167.exponent Elkies28.K28R032.datum168.exponent Elkies28.K28R032.datum169.exponent
    Elkies28.K28R032.datum167.root Elkies28.K28R032.datum168.root Elkies28.K28R032.datum169.root
    6584 6585 6586
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum167 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum167 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum168 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum168 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum169 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum169 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6586, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134735) =
      [(6584, 2), (6585, 2), (6586, 2)])

/-- Fully split scalar CSR row 134736, above 66587. -/
theorem row_134736 : ordinaryPi (FullData.A.row (134736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 66587) := ⟨Elkies28.K28R032.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134736 : Fin 149155) 66587
    Elkies28.K28R032.datum173.translatedRoot Elkies28.K28R032.datum174.translatedRoot Elkies28.K28R032.datum175.translatedRoot
    Elkies28.K28R032.datum173.exponent Elkies28.K28R032.datum174.exponent Elkies28.K28R032.datum175.exponent
    Elkies28.K28R032.datum173.root Elkies28.K28R032.datum174.root Elkies28.K28R032.datum175.root
    6590 6591 6592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum173 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum173 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum174 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum174 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum175 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum175 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134736) =
      [(6590, 2), (6591, 2), (6592, 2)])

/-- Fully split scalar CSR row 134737, above 66739. -/
theorem row_134737 : ordinaryPi (FullData.A.row (134737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 66739) := ⟨Elkies28.K28R032.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134737 : Fin 149155) 66739
    Elkies28.K28R032.datum182.translatedRoot Elkies28.K28R032.datum183.translatedRoot Elkies28.K28R032.datum184.translatedRoot
    Elkies28.K28R032.datum182.exponent Elkies28.K28R032.datum183.exponent Elkies28.K28R032.datum184.exponent
    Elkies28.K28R032.datum182.root Elkies28.K28R032.datum183.root Elkies28.K28R032.datum184.root
    6599 6600 6601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum182 ∈ Elkies28.K28C032.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum182 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum183 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum183 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum184 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum184 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134737) =
      [(6599, 2), (6600, 2), (6601, 2)])

/-- Fully split scalar CSR row 134738, above 66749. -/
theorem row_134738 : ordinaryPi (FullData.A.row (134738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 66749) := ⟨Elkies28.K28R032.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134738 : Fin 149155) 66749
    Elkies28.K28R032.datum185.translatedRoot Elkies28.K28R032.datum186.translatedRoot Elkies28.K28R032.datum187.translatedRoot
    Elkies28.K28R032.datum185.exponent Elkies28.K28R032.datum186.exponent Elkies28.K28R032.datum187.exponent
    Elkies28.K28R032.datum185.root Elkies28.K28R032.datum186.root Elkies28.K28R032.datum187.root
    6602 6603 6604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum185 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum185 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum186 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum186 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum187 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum187 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134738) =
      [(6602, 2), (6603, 2), (6604, 2)])

/-- Fully split scalar CSR row 134739, above 66943. -/
theorem row_134739 : ordinaryPi (FullData.A.row (134739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 66943) := ⟨Elkies28.K28R032.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134739 : Fin 149155) 66943
    Elkies28.K28R032.datum197.translatedRoot Elkies28.K28R032.datum198.translatedRoot Elkies28.K28R032.datum199.translatedRoot
    Elkies28.K28R032.datum197.exponent Elkies28.K28R032.datum198.exponent Elkies28.K28R032.datum199.exponent
    Elkies28.K28R032.datum197.root Elkies28.K28R032.datum198.root Elkies28.K28R032.datum199.root
    6614 6615 6616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum197 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum197 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum198 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum198 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum199 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum199 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134739) =
      [(6614, 2), (6615, 2), (6616, 2)])

/-- Fully split scalar CSR row 134740, above 66959. -/
theorem row_134740 : ordinaryPi (FullData.A.row (134740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 66959) := ⟨Elkies28.K28R033.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134740 : Fin 149155) 66959
    Elkies28.K28R033.datum002.translatedRoot Elkies28.K28R033.datum003.translatedRoot Elkies28.K28R033.datum004.translatedRoot
    Elkies28.K28R033.datum002.exponent Elkies28.K28R033.datum003.exponent Elkies28.K28R033.datum004.exponent
    Elkies28.K28R033.datum002.root Elkies28.K28R033.datum003.root Elkies28.K28R033.datum004.root
    6619 6620 6621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum002 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum002 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum003 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum003 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum004 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum004 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134740) =
      [(6619, 2), (6620, 2), (6621, 2)])

/-- Fully split scalar CSR row 134741, above 67073. -/
theorem row_134741 : ordinaryPi (FullData.A.row (134741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67073) := ⟨Elkies28.K28R033.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134741 : Fin 149155) 67073
    Elkies28.K28R033.datum011.translatedRoot Elkies28.K28R033.datum012.translatedRoot Elkies28.K28R033.datum013.translatedRoot
    Elkies28.K28R033.datum011.exponent Elkies28.K28R033.datum012.exponent Elkies28.K28R033.datum013.exponent
    Elkies28.K28R033.datum011.root Elkies28.K28R033.datum012.root Elkies28.K28R033.datum013.root
    6628 6629 6630
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum011 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum011 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum012 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum012 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum013 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum013 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6630, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134741) =
      [(6628, 2), (6629, 2), (6630, 2)])

/-- Fully split scalar CSR row 134742, above 67181. -/
theorem row_134742 : ordinaryPi (FullData.A.row (134742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67181) := ⟨Elkies28.K28R033.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134742 : Fin 149155) 67181
    Elkies28.K28R033.datum019.translatedRoot Elkies28.K28R033.datum020.translatedRoot Elkies28.K28R033.datum021.translatedRoot
    Elkies28.K28R033.datum019.exponent Elkies28.K28R033.datum020.exponent Elkies28.K28R033.datum021.exponent
    Elkies28.K28R033.datum019.root Elkies28.K28R033.datum020.root Elkies28.K28R033.datum021.root
    6636 6637 6638
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum019 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum019 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum020 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum020 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum021 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum021 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6638, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134742) =
      [(6636, 2), (6637, 2), (6638, 2)])

/-- Fully split scalar CSR row 134743, above 67189. -/
theorem row_134743 : ordinaryPi (FullData.A.row (134743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67189) := ⟨Elkies28.K28R033.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134743 : Fin 149155) 67189
    Elkies28.K28R033.datum022.translatedRoot Elkies28.K28R033.datum023.translatedRoot Elkies28.K28R033.datum024.translatedRoot
    Elkies28.K28R033.datum022.exponent Elkies28.K28R033.datum023.exponent Elkies28.K28R033.datum024.exponent
    Elkies28.K28R033.datum022.root Elkies28.K28R033.datum023.root Elkies28.K28R033.datum024.root
    6639 6640 6641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum022 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum022 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum023 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum023 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum024 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum024 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134743) =
      [(6639, 2), (6640, 2), (6641, 2)])

/-- Fully split scalar CSR row 134744, above 67213. -/
theorem row_134744 : ordinaryPi (FullData.A.row (134744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67213) := ⟨Elkies28.K28R033.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134744 : Fin 149155) 67213
    Elkies28.K28R033.datum026.translatedRoot Elkies28.K28R033.datum027.translatedRoot Elkies28.K28R033.datum028.translatedRoot
    Elkies28.K28R033.datum026.exponent Elkies28.K28R033.datum027.exponent Elkies28.K28R033.datum028.exponent
    Elkies28.K28R033.datum026.root Elkies28.K28R033.datum027.root Elkies28.K28R033.datum028.root
    6643 6644 6645
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum026 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum026 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum027 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum027 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum028 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum028 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6645, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134744) =
      [(6643, 2), (6644, 2), (6645, 2)])

/-- Fully split scalar CSR row 134745, above 67247. -/
theorem row_134745 : ordinaryPi (FullData.A.row (134745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67247) := ⟨Elkies28.K28R033.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134745 : Fin 149155) 67247
    Elkies28.K28R033.datum032.translatedRoot Elkies28.K28R033.datum033.translatedRoot Elkies28.K28R033.datum034.translatedRoot
    Elkies28.K28R033.datum032.exponent Elkies28.K28R033.datum033.exponent Elkies28.K28R033.datum034.exponent
    Elkies28.K28R033.datum032.root Elkies28.K28R033.datum033.root Elkies28.K28R033.datum034.root
    6649 6650 6651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum032 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum032 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum033 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum033 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum034 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum034 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134745) =
      [(6649, 2), (6650, 2), (6651, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
