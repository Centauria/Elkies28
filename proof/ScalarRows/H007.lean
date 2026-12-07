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
/-- Fully split scalar CSR row 134345, above 41149. -/
theorem row_134345 : ordinaryPi (FullData.A.row (134345 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 41149) := ⟨Elkies28.K28R021.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134345 : Fin 149155) 41149
    Elkies28.K28R021.datum032.translatedRoot Elkies28.K28R021.datum033.translatedRoot Elkies28.K28R021.datum034.translatedRoot
    Elkies28.K28R021.datum032.exponent Elkies28.K28R021.datum033.exponent Elkies28.K28R021.datum034.exponent
    Elkies28.K28R021.datum032.root Elkies28.K28R021.datum033.root Elkies28.K28R021.datum034.root
    4247 4248 4249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum032 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum032 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum033 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum033 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum034 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum034 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134345) =
      [(4247, 2), (4248, 2), (4249, 2)])

/-- Fully split scalar CSR row 134346, above 41281. -/
theorem row_134346 : ordinaryPi (FullData.A.row (134346 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 41281) := ⟨Elkies28.K28R021.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134346 : Fin 149155) 41281
    Elkies28.K28R021.datum042.translatedRoot Elkies28.K28R021.datum043.translatedRoot Elkies28.K28R021.datum044.translatedRoot
    Elkies28.K28R021.datum042.exponent Elkies28.K28R021.datum043.exponent Elkies28.K28R021.datum044.exponent
    Elkies28.K28R021.datum042.root Elkies28.K28R021.datum043.root Elkies28.K28R021.datum044.root
    4257 4258 4259
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum042 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum042 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum043 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum043 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum044 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum044 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4259, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134346) =
      [(4257, 2), (4258, 2), (4259, 2)])

/-- Fully split scalar CSR row 134347, above 41453. -/
theorem row_134347 : ordinaryPi (FullData.A.row (134347 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 41453) := ⟨Elkies28.K28R021.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134347 : Fin 149155) 41453
    Elkies28.K28R021.datum052.translatedRoot Elkies28.K28R021.datum053.translatedRoot Elkies28.K28R021.datum054.translatedRoot
    Elkies28.K28R021.datum052.exponent Elkies28.K28R021.datum053.exponent Elkies28.K28R021.datum054.exponent
    Elkies28.K28R021.datum052.root Elkies28.K28R021.datum053.root Elkies28.K28R021.datum054.root
    4267 4268 4269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum052 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum052 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum053 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum053 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum054 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum054 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134347) =
      [(4267, 2), (4268, 2), (4269, 2)])

/-- Fully split scalar CSR row 134348, above 41579. -/
theorem row_134348 : ordinaryPi (FullData.A.row (134348 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 41579) := ⟨Elkies28.K28R021.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134348 : Fin 149155) 41579
    Elkies28.K28R021.datum062.translatedRoot Elkies28.K28R021.datum063.translatedRoot Elkies28.K28R021.datum064.translatedRoot
    Elkies28.K28R021.datum062.exponent Elkies28.K28R021.datum063.exponent Elkies28.K28R021.datum064.exponent
    Elkies28.K28R021.datum062.root Elkies28.K28R021.datum063.root Elkies28.K28R021.datum064.root
    4277 4278 4279
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum062 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum062 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum063 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum063 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum064 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum064 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4279, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134348) =
      [(4277, 2), (4278, 2), (4279, 2)])

/-- Fully split scalar CSR row 134349, above 41627. -/
theorem row_134349 : ordinaryPi (FullData.A.row (134349 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 41627) := ⟨Elkies28.K28R021.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134349 : Fin 149155) 41627
    Elkies28.K28R021.datum071.translatedRoot Elkies28.K28R021.datum072.translatedRoot Elkies28.K28R021.datum073.translatedRoot
    Elkies28.K28R021.datum071.exponent Elkies28.K28R021.datum072.exponent Elkies28.K28R021.datum073.exponent
    Elkies28.K28R021.datum071.root Elkies28.K28R021.datum072.root Elkies28.K28R021.datum073.root
    4286 4287 4288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum071 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum071 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum072 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum072 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum073 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum073 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134349) =
      [(4286, 2), (4287, 2), (4288, 2)])

/-- Fully split scalar CSR row 134350, above 41647. -/
theorem row_134350 : ordinaryPi (FullData.A.row (134350 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 41647) := ⟨Elkies28.K28R021.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134350 : Fin 149155) 41647
    Elkies28.K28R021.datum074.translatedRoot Elkies28.K28R021.datum075.translatedRoot Elkies28.K28R021.datum076.translatedRoot
    Elkies28.K28R021.datum074.exponent Elkies28.K28R021.datum075.exponent Elkies28.K28R021.datum076.exponent
    Elkies28.K28R021.datum074.root Elkies28.K28R021.datum075.root Elkies28.K28R021.datum076.root
    4289 4290 4291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum074 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum074 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum075 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum075 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum076 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum076 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134350) =
      [(4289, 2), (4290, 2), (4291, 2)])

/-- Fully split scalar CSR row 134351, above 41903. -/
theorem row_134351 : ordinaryPi (FullData.A.row (134351 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 41903) := ⟨Elkies28.K28R021.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134351 : Fin 149155) 41903
    Elkies28.K28R021.datum092.translatedRoot Elkies28.K28R021.datum093.translatedRoot Elkies28.K28R021.datum094.translatedRoot
    Elkies28.K28R021.datum092.exponent Elkies28.K28R021.datum093.exponent Elkies28.K28R021.datum094.exponent
    Elkies28.K28R021.datum092.root Elkies28.K28R021.datum093.root Elkies28.K28R021.datum094.root
    4307 4308 4309
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum092 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum092 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum093 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum093 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum094 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum094 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4309, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134351) =
      [(4307, 2), (4308, 2), (4309, 2)])

/-- Fully split scalar CSR row 134352, above 41947. -/
theorem row_134352 : ordinaryPi (FullData.A.row (134352 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 41947) := ⟨Elkies28.K28R021.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134352 : Fin 149155) 41947
    Elkies28.K28R021.datum097.translatedRoot Elkies28.K28R021.datum098.translatedRoot Elkies28.K28R021.datum099.translatedRoot
    Elkies28.K28R021.datum097.exponent Elkies28.K28R021.datum098.exponent Elkies28.K28R021.datum099.exponent
    Elkies28.K28R021.datum097.root Elkies28.K28R021.datum098.root Elkies28.K28R021.datum099.root
    4312 4313 4314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum097 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum097 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum098 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum098 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum099 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum099 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134352) =
      [(4312, 2), (4313, 2), (4314, 2)])

/-- Fully split scalar CSR row 134353, above 41959. -/
theorem row_134353 : ordinaryPi (FullData.A.row (134353 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 41959) := ⟨Elkies28.K28R021.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134353 : Fin 149155) 41959
    Elkies28.K28R021.datum101.translatedRoot Elkies28.K28R021.datum102.translatedRoot Elkies28.K28R021.datum103.translatedRoot
    Elkies28.K28R021.datum101.exponent Elkies28.K28R021.datum102.exponent Elkies28.K28R021.datum103.exponent
    Elkies28.K28R021.datum101.root Elkies28.K28R021.datum102.root Elkies28.K28R021.datum103.root
    4316 4317 4318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum101 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum101 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum102 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum102 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum103 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum103 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134353) =
      [(4316, 2), (4317, 2), (4318, 2)])

/-- Fully split scalar CSR row 134354, above 42131. -/
theorem row_134354 : ordinaryPi (FullData.A.row (134354 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 42131) := ⟨Elkies28.K28R021.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134354 : Fin 149155) 42131
    Elkies28.K28R021.datum112.translatedRoot Elkies28.K28R021.datum113.translatedRoot Elkies28.K28R021.datum114.translatedRoot
    Elkies28.K28R021.datum112.exponent Elkies28.K28R021.datum113.exponent Elkies28.K28R021.datum114.exponent
    Elkies28.K28R021.datum112.root Elkies28.K28R021.datum113.root Elkies28.K28R021.datum114.root
    4327 4328 4329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum112 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum112 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum113 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum113 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum114 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum114 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134354) =
      [(4327, 2), (4328, 2), (4329, 2)])

/-- Fully split scalar CSR row 134355, above 42157. -/
theorem row_134355 : ordinaryPi (FullData.A.row (134355 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 42157) := ⟨Elkies28.K28R021.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134355 : Fin 149155) 42157
    Elkies28.K28R021.datum115.translatedRoot Elkies28.K28R021.datum116.translatedRoot Elkies28.K28R021.datum117.translatedRoot
    Elkies28.K28R021.datum115.exponent Elkies28.K28R021.datum116.exponent Elkies28.K28R021.datum117.exponent
    Elkies28.K28R021.datum115.root Elkies28.K28R021.datum116.root Elkies28.K28R021.datum117.root
    4330 4331 4332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum115 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum115 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum116 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum116 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum117 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum117 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134355) =
      [(4330, 2), (4331, 2), (4332, 2)])

/-- Fully split scalar CSR row 134356, above 42209. -/
theorem row_134356 : ordinaryPi (FullData.A.row (134356 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 42209) := ⟨Elkies28.K28R021.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134356 : Fin 149155) 42209
    Elkies28.K28R021.datum122.translatedRoot Elkies28.K28R021.datum123.translatedRoot Elkies28.K28R021.datum124.translatedRoot
    Elkies28.K28R021.datum122.exponent Elkies28.K28R021.datum123.exponent Elkies28.K28R021.datum124.exponent
    Elkies28.K28R021.datum122.root Elkies28.K28R021.datum123.root Elkies28.K28R021.datum124.root
    4337 4338 4339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum122 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum122 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum123 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum123 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum124 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum124 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134356) =
      [(4337, 2), (4338, 2), (4339, 2)])

/-- Fully split scalar CSR row 134357, above 42227. -/
theorem row_134357 : ordinaryPi (FullData.A.row (134357 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 42227) := ⟨Elkies28.K28R021.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134357 : Fin 149155) 42227
    Elkies28.K28R021.datum126.translatedRoot Elkies28.K28R021.datum127.translatedRoot Elkies28.K28R021.datum128.translatedRoot
    Elkies28.K28R021.datum126.exponent Elkies28.K28R021.datum127.exponent Elkies28.K28R021.datum128.exponent
    Elkies28.K28R021.datum126.root Elkies28.K28R021.datum127.root Elkies28.K28R021.datum128.root
    4341 4342 4343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum126 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum126 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum127 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum127 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum128 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum128 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134357) =
      [(4341, 2), (4342, 2), (4343, 2)])

/-- Fully split scalar CSR row 134358, above 42331. -/
theorem row_134358 : ordinaryPi (FullData.A.row (134358 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 42331) := ⟨Elkies28.K28R021.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134358 : Fin 149155) 42331
    Elkies28.K28R021.datum132.translatedRoot Elkies28.K28R021.datum133.translatedRoot Elkies28.K28R021.datum134.translatedRoot
    Elkies28.K28R021.datum132.exponent Elkies28.K28R021.datum133.exponent Elkies28.K28R021.datum134.exponent
    Elkies28.K28R021.datum132.root Elkies28.K28R021.datum133.root Elkies28.K28R021.datum134.root
    4347 4348 4349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum132 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum132 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum133 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum133 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum134 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum134 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134358) =
      [(4347, 2), (4348, 2), (4349, 2)])

/-- Fully split scalar CSR row 134359, above 42373. -/
theorem row_134359 : ordinaryPi (FullData.A.row (134359 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 42373) := ⟨Elkies28.K28R021.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134359 : Fin 149155) 42373
    Elkies28.K28R021.datum137.translatedRoot Elkies28.K28R021.datum138.translatedRoot Elkies28.K28R021.datum139.translatedRoot
    Elkies28.K28R021.datum137.exponent Elkies28.K28R021.datum138.exponent Elkies28.K28R021.datum139.exponent
    Elkies28.K28R021.datum137.root Elkies28.K28R021.datum138.root Elkies28.K28R021.datum139.root
    4352 4353 4354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum137 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum137 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum138 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum138 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum139 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum139 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134359) =
      [(4352, 2), (4353, 2), (4354, 2)])

/-- Fully split scalar CSR row 134360, above 42437. -/
theorem row_134360 : ordinaryPi (FullData.A.row (134360 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 42437) := ⟨Elkies28.K28R021.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134360 : Fin 149155) 42437
    Elkies28.K28R021.datum143.translatedRoot Elkies28.K28R021.datum144.translatedRoot Elkies28.K28R021.datum145.translatedRoot
    Elkies28.K28R021.datum143.exponent Elkies28.K28R021.datum144.exponent Elkies28.K28R021.datum145.exponent
    Elkies28.K28R021.datum143.root Elkies28.K28R021.datum144.root Elkies28.K28R021.datum145.root
    4358 4359 4360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum143 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum143 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum144 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum144 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum145 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum145 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134360) =
      [(4358, 2), (4359, 2), (4360, 2)])

/-- Fully split scalar CSR row 134361, above 42461. -/
theorem row_134361 : ordinaryPi (FullData.A.row (134361 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 42461) := ⟨Elkies28.K28R021.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134361 : Fin 149155) 42461
    Elkies28.K28R021.datum147.translatedRoot Elkies28.K28R021.datum148.translatedRoot Elkies28.K28R021.datum149.translatedRoot
    Elkies28.K28R021.datum147.exponent Elkies28.K28R021.datum148.exponent Elkies28.K28R021.datum149.exponent
    Elkies28.K28R021.datum147.root Elkies28.K28R021.datum148.root Elkies28.K28R021.datum149.root
    4362 4363 4364
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum147 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum147 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum148 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum148 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum149 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum149 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4364, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134361) =
      [(4362, 2), (4363, 2), (4364, 2)])

/-- Fully split scalar CSR row 134362, above 42487. -/
theorem row_134362 : ordinaryPi (FullData.A.row (134362 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 42487) := ⟨Elkies28.K28R021.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134362 : Fin 149155) 42487
    Elkies28.K28R021.datum152.translatedRoot Elkies28.K28R021.datum153.translatedRoot Elkies28.K28R021.datum154.translatedRoot
    Elkies28.K28R021.datum152.exponent Elkies28.K28R021.datum153.exponent Elkies28.K28R021.datum154.exponent
    Elkies28.K28R021.datum152.root Elkies28.K28R021.datum153.root Elkies28.K28R021.datum154.root
    4367 4368 4369
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum152 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum152 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum153 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum153 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum154 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum154 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4369, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134362) =
      [(4367, 2), (4368, 2), (4369, 2)])

/-- Fully split scalar CSR row 134363, above 42577. -/
theorem row_134363 : ordinaryPi (FullData.A.row (134363 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 42577) := ⟨Elkies28.K28R021.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134363 : Fin 149155) 42577
    Elkies28.K28R021.datum159.translatedRoot Elkies28.K28R021.datum160.translatedRoot Elkies28.K28R021.datum161.translatedRoot
    Elkies28.K28R021.datum159.exponent Elkies28.K28R021.datum160.exponent Elkies28.K28R021.datum161.exponent
    Elkies28.K28R021.datum159.root Elkies28.K28R021.datum160.root Elkies28.K28R021.datum161.root
    4374 4375 4376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum159 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum159 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum160 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum160 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum161 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum161 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134363) =
      [(4374, 2), (4375, 2), (4376, 2)])

/-- Fully split scalar CSR row 134364, above 42709. -/
theorem row_134364 : ordinaryPi (FullData.A.row (134364 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 42709) := ⟨Elkies28.K28R021.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134364 : Fin 149155) 42709
    Elkies28.K28R021.datum170.translatedRoot Elkies28.K28R021.datum171.translatedRoot Elkies28.K28R021.datum172.translatedRoot
    Elkies28.K28R021.datum170.exponent Elkies28.K28R021.datum171.exponent Elkies28.K28R021.datum172.exponent
    Elkies28.K28R021.datum170.root Elkies28.K28R021.datum171.root Elkies28.K28R021.datum172.root
    4385 4386 4387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum170 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum170 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum171 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum171 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum172 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum172 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134364) =
      [(4385, 2), (4386, 2), (4387, 2)])

/-- Fully split scalar CSR row 134365, above 42719. -/
theorem row_134365 : ordinaryPi (FullData.A.row (134365 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 42719) := ⟨Elkies28.K28R021.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134365 : Fin 149155) 42719
    Elkies28.K28R021.datum173.translatedRoot Elkies28.K28R021.datum174.translatedRoot Elkies28.K28R021.datum175.translatedRoot
    Elkies28.K28R021.datum173.exponent Elkies28.K28R021.datum174.exponent Elkies28.K28R021.datum175.exponent
    Elkies28.K28R021.datum173.root Elkies28.K28R021.datum174.root Elkies28.K28R021.datum175.root
    4388 4389 4390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum173 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum173 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum174 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum174 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum175 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum175 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134365) =
      [(4388, 2), (4389, 2), (4390, 2)])

/-- Fully split scalar CSR row 134366, above 42743. -/
theorem row_134366 : ordinaryPi (FullData.A.row (134366 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 42743) := ⟨Elkies28.K28R021.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134366 : Fin 149155) 42743
    Elkies28.K28R021.datum178.translatedRoot Elkies28.K28R021.datum179.translatedRoot Elkies28.K28R021.datum180.translatedRoot
    Elkies28.K28R021.datum178.exponent Elkies28.K28R021.datum179.exponent Elkies28.K28R021.datum180.exponent
    Elkies28.K28R021.datum178.root Elkies28.K28R021.datum179.root Elkies28.K28R021.datum180.root
    4393 4394 4395
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum178 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum178 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum179 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum179 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum180 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum180 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4395, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134366) =
      [(4393, 2), (4394, 2), (4395, 2)])

/-- Fully split scalar CSR row 134367, above 43093. -/
theorem row_134367 : ordinaryPi (FullData.A.row (134367 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 43093) := ⟨Elkies28.K28R022.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134367 : Fin 149155) 43093
    Elkies28.K28R022.datum002.translatedRoot Elkies28.K28R022.datum003.translatedRoot Elkies28.K28R022.datum004.translatedRoot
    Elkies28.K28R022.datum002.exponent Elkies28.K28R022.datum003.exponent Elkies28.K28R022.datum004.exponent
    Elkies28.K28R022.datum002.root Elkies28.K28R022.datum003.root Elkies28.K28R022.datum004.root
    4417 4418 4419
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum002 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum002 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum003 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum003 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum004 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum004 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4419, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134367) =
      [(4417, 2), (4418, 2), (4419, 2)])

/-- Fully split scalar CSR row 134368, above 43103. -/
theorem row_134368 : ordinaryPi (FullData.A.row (134368 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 43103) := ⟨Elkies28.K28R022.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134368 : Fin 149155) 43103
    Elkies28.K28R022.datum005.translatedRoot Elkies28.K28R022.datum006.translatedRoot Elkies28.K28R022.datum007.translatedRoot
    Elkies28.K28R022.datum005.exponent Elkies28.K28R022.datum006.exponent Elkies28.K28R022.datum007.exponent
    Elkies28.K28R022.datum005.root Elkies28.K28R022.datum006.root Elkies28.K28R022.datum007.root
    4420 4421 4422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum005 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum005 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum006 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum006 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum007 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum007 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134368) =
      [(4420, 2), (4421, 2), (4422, 2)])

/-- Fully split scalar CSR row 134369, above 43159. -/
theorem row_134369 : ordinaryPi (FullData.A.row (134369 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 43159) := ⟨Elkies28.K28R022.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134369 : Fin 149155) 43159
    Elkies28.K28R022.datum011.translatedRoot Elkies28.K28R022.datum012.translatedRoot Elkies28.K28R022.datum013.translatedRoot
    Elkies28.K28R022.datum011.exponent Elkies28.K28R022.datum012.exponent Elkies28.K28R022.datum013.exponent
    Elkies28.K28R022.datum011.root Elkies28.K28R022.datum012.root Elkies28.K28R022.datum013.root
    4426 4427 4428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum011 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum011 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum012 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum012 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum013 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum013 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134369) =
      [(4426, 2), (4427, 2), (4428, 2)])

/-- Fully split scalar CSR row 134370, above 43291. -/
theorem row_134370 : ordinaryPi (FullData.A.row (134370 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 43291) := ⟨Elkies28.K28R022.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134370 : Fin 149155) 43291
    Elkies28.K28R022.datum022.translatedRoot Elkies28.K28R022.datum023.translatedRoot Elkies28.K28R022.datum024.translatedRoot
    Elkies28.K28R022.datum022.exponent Elkies28.K28R022.datum023.exponent Elkies28.K28R022.datum024.exponent
    Elkies28.K28R022.datum022.root Elkies28.K28R022.datum023.root Elkies28.K28R022.datum024.root
    4437 4438 4439
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum022 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum022 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum023 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum023 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum024 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum024 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4439, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134370) =
      [(4437, 2), (4438, 2), (4439, 2)])

/-- Fully split scalar CSR row 134371, above 43403. -/
theorem row_134371 : ordinaryPi (FullData.A.row (134371 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 43403) := ⟨Elkies28.K28R022.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134371 : Fin 149155) 43403
    Elkies28.K28R022.datum029.translatedRoot Elkies28.K28R022.datum030.translatedRoot Elkies28.K28R022.datum031.translatedRoot
    Elkies28.K28R022.datum029.exponent Elkies28.K28R022.datum030.exponent Elkies28.K28R022.datum031.exponent
    Elkies28.K28R022.datum029.root Elkies28.K28R022.datum030.root Elkies28.K28R022.datum031.root
    4444 4445 4446
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum029 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum029 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum030 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum030 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum031 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum031 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4446, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134371) =
      [(4444, 2), (4445, 2), (4446, 2)])

/-- Fully split scalar CSR row 134372, above 43451. -/
theorem row_134372 : ordinaryPi (FullData.A.row (134372 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 43451) := ⟨Elkies28.K28R022.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134372 : Fin 149155) 43451
    Elkies28.K28R022.datum035.translatedRoot Elkies28.K28R022.datum036.translatedRoot Elkies28.K28R022.datum037.translatedRoot
    Elkies28.K28R022.datum035.exponent Elkies28.K28R022.datum036.exponent Elkies28.K28R022.datum037.exponent
    Elkies28.K28R022.datum035.root Elkies28.K28R022.datum036.root Elkies28.K28R022.datum037.root
    4450 4451 4452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum035 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum035 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum036 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum036 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum037 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum037 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134372) =
      [(4450, 2), (4451, 2), (4452, 2)])

/-- Fully split scalar CSR row 134373, above 43633. -/
theorem row_134373 : ordinaryPi (FullData.A.row (134373 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 43633) := ⟨Elkies28.K28R022.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134373 : Fin 149155) 43633
    Elkies28.K28R022.datum045.translatedRoot Elkies28.K28R022.datum046.translatedRoot Elkies28.K28R022.datum047.translatedRoot
    Elkies28.K28R022.datum045.exponent Elkies28.K28R022.datum046.exponent Elkies28.K28R022.datum047.exponent
    Elkies28.K28R022.datum045.root Elkies28.K28R022.datum046.root Elkies28.K28R022.datum047.root
    4460 4461 4462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum045 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum045 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum046 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum046 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum047 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum047 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134373) =
      [(4460, 2), (4461, 2), (4462, 2)])

/-- Fully split scalar CSR row 134374, above 43649. -/
theorem row_134374 : ordinaryPi (FullData.A.row (134374 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 43649) := ⟨Elkies28.K28R022.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134374 : Fin 149155) 43649
    Elkies28.K28R022.datum048.translatedRoot Elkies28.K28R022.datum049.translatedRoot Elkies28.K28R022.datum050.translatedRoot
    Elkies28.K28R022.datum048.exponent Elkies28.K28R022.datum049.exponent Elkies28.K28R022.datum050.exponent
    Elkies28.K28R022.datum048.root Elkies28.K28R022.datum049.root Elkies28.K28R022.datum050.root
    4463 4464 4465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum048 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum048 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum049 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum049 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum050 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum050 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134374) =
      [(4463, 2), (4464, 2), (4465, 2)])

/-- Fully split scalar CSR row 134375, above 43789. -/
theorem row_134375 : ordinaryPi (FullData.A.row (134375 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 43789) := ⟨Elkies28.K28R022.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134375 : Fin 149155) 43789
    Elkies28.K28R022.datum057.translatedRoot Elkies28.K28R022.datum058.translatedRoot Elkies28.K28R022.datum059.translatedRoot
    Elkies28.K28R022.datum057.exponent Elkies28.K28R022.datum058.exponent Elkies28.K28R022.datum059.exponent
    Elkies28.K28R022.datum057.root Elkies28.K28R022.datum058.root Elkies28.K28R022.datum059.root
    4472 4473 4474
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum057 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum057 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum058 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum058 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum059 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum059 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4474, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134375) =
      [(4472, 2), (4473, 2), (4474, 2)])

/-- Fully split scalar CSR row 134376, above 43943. -/
theorem row_134376 : ordinaryPi (FullData.A.row (134376 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 43943) := ⟨Elkies28.K28R022.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134376 : Fin 149155) 43943
    Elkies28.K28R022.datum068.translatedRoot Elkies28.K28R022.datum069.translatedRoot Elkies28.K28R022.datum070.translatedRoot
    Elkies28.K28R022.datum068.exponent Elkies28.K28R022.datum069.exponent Elkies28.K28R022.datum070.exponent
    Elkies28.K28R022.datum068.root Elkies28.K28R022.datum069.root Elkies28.K28R022.datum070.root
    4483 4484 4485
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum068 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum068 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum069 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum069 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum070 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum070 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4485, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134376) =
      [(4483, 2), (4484, 2), (4485, 2)])

/-- Fully split scalar CSR row 134377, above 43991. -/
theorem row_134377 : ordinaryPi (FullData.A.row (134377 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 43991) := ⟨Elkies28.K28R022.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134377 : Fin 149155) 43991
    Elkies28.K28R022.datum076.translatedRoot Elkies28.K28R022.datum077.translatedRoot Elkies28.K28R022.datum078.translatedRoot
    Elkies28.K28R022.datum076.exponent Elkies28.K28R022.datum077.exponent Elkies28.K28R022.datum078.exponent
    Elkies28.K28R022.datum076.root Elkies28.K28R022.datum077.root Elkies28.K28R022.datum078.root
    4491 4492 4493
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum076 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum076 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum077 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum077 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum078 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum078 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4493, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134377) =
      [(4491, 2), (4492, 2), (4493, 2)])

/-- Fully split scalar CSR row 134378, above 43997. -/
theorem row_134378 : ordinaryPi (FullData.A.row (134378 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 43997) := ⟨Elkies28.K28R022.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134378 : Fin 149155) 43997
    Elkies28.K28R022.datum079.translatedRoot Elkies28.K28R022.datum080.translatedRoot Elkies28.K28R022.datum081.translatedRoot
    Elkies28.K28R022.datum079.exponent Elkies28.K28R022.datum080.exponent Elkies28.K28R022.datum081.exponent
    Elkies28.K28R022.datum079.root Elkies28.K28R022.datum080.root Elkies28.K28R022.datum081.root
    4494 4495 4496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum079 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum079 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum080 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum080 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum081 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum081 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134378) =
      [(4494, 2), (4495, 2), (4496, 2)])

/-- Fully split scalar CSR row 134379, above 44041. -/
theorem row_134379 : ordinaryPi (FullData.A.row (134379 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 44041) := ⟨Elkies28.K28R022.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134379 : Fin 149155) 44041
    Elkies28.K28R022.datum085.translatedRoot Elkies28.K28R022.datum086.translatedRoot Elkies28.K28R022.datum087.translatedRoot
    Elkies28.K28R022.datum085.exponent Elkies28.K28R022.datum086.exponent Elkies28.K28R022.datum087.exponent
    Elkies28.K28R022.datum085.root Elkies28.K28R022.datum086.root Elkies28.K28R022.datum087.root
    4500 4501 4502
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum085 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum085 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum086 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum086 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum087 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum087 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4502, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134379) =
      [(4500, 2), (4501, 2), (4502, 2)])

/-- Fully split scalar CSR row 134380, above 44059. -/
theorem row_134380 : ordinaryPi (FullData.A.row (134380 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 44059) := ⟨Elkies28.K28R022.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134380 : Fin 149155) 44059
    Elkies28.K28R022.datum088.translatedRoot Elkies28.K28R022.datum089.translatedRoot Elkies28.K28R022.datum090.translatedRoot
    Elkies28.K28R022.datum088.exponent Elkies28.K28R022.datum089.exponent Elkies28.K28R022.datum090.exponent
    Elkies28.K28R022.datum088.root Elkies28.K28R022.datum089.root Elkies28.K28R022.datum090.root
    4503 4504 4505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum088 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum088 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum089 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum089 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum090 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum090 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134380) =
      [(4503, 2), (4504, 2), (4505, 2)])

/-- Fully split scalar CSR row 134381, above 44087. -/
theorem row_134381 : ordinaryPi (FullData.A.row (134381 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 44087) := ⟨Elkies28.K28R022.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134381 : Fin 149155) 44087
    Elkies28.K28R022.datum091.translatedRoot Elkies28.K28R022.datum092.translatedRoot Elkies28.K28R022.datum093.translatedRoot
    Elkies28.K28R022.datum091.exponent Elkies28.K28R022.datum092.exponent Elkies28.K28R022.datum093.exponent
    Elkies28.K28R022.datum091.root Elkies28.K28R022.datum092.root Elkies28.K28R022.datum093.root
    4506 4507 4508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum091 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum091 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum092 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum092 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum093 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum093 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134381) =
      [(4506, 2), (4507, 2), (4508, 2)])

/-- Fully split scalar CSR row 134382, above 44089. -/
theorem row_134382 : ordinaryPi (FullData.A.row (134382 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 44089) := ⟨Elkies28.K28R022.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134382 : Fin 149155) 44089
    Elkies28.K28R022.datum094.translatedRoot Elkies28.K28R022.datum095.translatedRoot Elkies28.K28R022.datum096.translatedRoot
    Elkies28.K28R022.datum094.exponent Elkies28.K28R022.datum095.exponent Elkies28.K28R022.datum096.exponent
    Elkies28.K28R022.datum094.root Elkies28.K28R022.datum095.root Elkies28.K28R022.datum096.root
    4509 4510 4511
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum094 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum094 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum095 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum095 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum096 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum096 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4511, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134382) =
      [(4509, 2), (4510, 2), (4511, 2)])

/-- Fully split scalar CSR row 134383, above 44123. -/
theorem row_134383 : ordinaryPi (FullData.A.row (134383 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 44123) := ⟨Elkies28.K28R022.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134383 : Fin 149155) 44123
    Elkies28.K28R022.datum098.translatedRoot Elkies28.K28R022.datum099.translatedRoot Elkies28.K28R022.datum100.translatedRoot
    Elkies28.K28R022.datum098.exponent Elkies28.K28R022.datum099.exponent Elkies28.K28R022.datum100.exponent
    Elkies28.K28R022.datum098.root Elkies28.K28R022.datum099.root Elkies28.K28R022.datum100.root
    4513 4514 4515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum098 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum098 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum099 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum099 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum100 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum100 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134383) =
      [(4513, 2), (4514, 2), (4515, 2)])

/-- Fully split scalar CSR row 134384, above 44159. -/
theorem row_134384 : ordinaryPi (FullData.A.row (134384 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 44159) := ⟨Elkies28.K28R022.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134384 : Fin 149155) 44159
    Elkies28.K28R022.datum103.translatedRoot Elkies28.K28R022.datum104.translatedRoot Elkies28.K28R022.datum105.translatedRoot
    Elkies28.K28R022.datum103.exponent Elkies28.K28R022.datum104.exponent Elkies28.K28R022.datum105.exponent
    Elkies28.K28R022.datum103.root Elkies28.K28R022.datum104.root Elkies28.K28R022.datum105.root
    4518 4519 4520
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum103 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum103 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum104 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum104 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum105 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum105 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4520, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134384) =
      [(4518, 2), (4519, 2), (4520, 2)])

/-- Fully split scalar CSR row 134385, above 44533. -/
theorem row_134385 : ordinaryPi (FullData.A.row (134385 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 44533) := ⟨Elkies28.K28R022.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134385 : Fin 149155) 44533
    Elkies28.K28R022.datum126.translatedRoot Elkies28.K28R022.datum127.translatedRoot Elkies28.K28R022.datum128.translatedRoot
    Elkies28.K28R022.datum126.exponent Elkies28.K28R022.datum127.exponent Elkies28.K28R022.datum128.exponent
    Elkies28.K28R022.datum126.root Elkies28.K28R022.datum127.root Elkies28.K28R022.datum128.root
    4541 4542 4543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum126 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum126 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum127 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum127 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum128 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum128 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134385) =
      [(4541, 2), (4542, 2), (4543, 2)])

/-- Fully split scalar CSR row 134386, above 44621. -/
theorem row_134386 : ordinaryPi (FullData.A.row (134386 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 44621) := ⟨Elkies28.K28R022.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134386 : Fin 149155) 44621
    Elkies28.K28R022.datum132.translatedRoot Elkies28.K28R022.datum133.translatedRoot Elkies28.K28R022.datum134.translatedRoot
    Elkies28.K28R022.datum132.exponent Elkies28.K28R022.datum133.exponent Elkies28.K28R022.datum134.exponent
    Elkies28.K28R022.datum132.root Elkies28.K28R022.datum133.root Elkies28.K28R022.datum134.root
    4547 4548 4549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum132 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum132 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum133 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum133 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum134 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum134 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134386) =
      [(4547, 2), (4548, 2), (4549, 2)])

/-- Fully split scalar CSR row 134387, above 44651. -/
theorem row_134387 : ordinaryPi (FullData.A.row (134387 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 44651) := ⟨Elkies28.K28R022.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134387 : Fin 149155) 44651
    Elkies28.K28R022.datum136.translatedRoot Elkies28.K28R022.datum137.translatedRoot Elkies28.K28R022.datum138.translatedRoot
    Elkies28.K28R022.datum136.exponent Elkies28.K28R022.datum137.exponent Elkies28.K28R022.datum138.exponent
    Elkies28.K28R022.datum136.root Elkies28.K28R022.datum137.root Elkies28.K28R022.datum138.root
    4551 4552 4553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum136 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum136 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum137 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum137 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum138 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum138 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134387) =
      [(4551, 2), (4552, 2), (4553, 2)])

/-- Fully split scalar CSR row 134388, above 44789. -/
theorem row_134388 : ordinaryPi (FullData.A.row (134388 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 44789) := ⟨Elkies28.K28R022.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134388 : Fin 149155) 44789
    Elkies28.K28R022.datum146.translatedRoot Elkies28.K28R022.datum147.translatedRoot Elkies28.K28R022.datum148.translatedRoot
    Elkies28.K28R022.datum146.exponent Elkies28.K28R022.datum147.exponent Elkies28.K28R022.datum148.exponent
    Elkies28.K28R022.datum146.root Elkies28.K28R022.datum147.root Elkies28.K28R022.datum148.root
    4561 4562 4563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum146 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum146 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum147 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum147 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum148 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum148 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134388) =
      [(4561, 2), (4562, 2), (4563, 2)])

/-- Fully split scalar CSR row 134389, above 44879. -/
theorem row_134389 : ordinaryPi (FullData.A.row (134389 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 44879) := ⟨Elkies28.K28R022.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134389 : Fin 149155) 44879
    Elkies28.K28R022.datum152.translatedRoot Elkies28.K28R022.datum153.translatedRoot Elkies28.K28R022.datum154.translatedRoot
    Elkies28.K28R022.datum152.exponent Elkies28.K28R022.datum153.exponent Elkies28.K28R022.datum154.exponent
    Elkies28.K28R022.datum152.root Elkies28.K28R022.datum153.root Elkies28.K28R022.datum154.root
    4567 4568 4569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum152 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum152 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum153 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum153 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum154 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum154 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134389) =
      [(4567, 2), (4568, 2), (4569, 2)])

/-- Fully split scalar CSR row 134390, above 44917. -/
theorem row_134390 : ordinaryPi (FullData.A.row (134390 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 44917) := ⟨Elkies28.K28R022.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134390 : Fin 149155) 44917
    Elkies28.K28R022.datum158.translatedRoot Elkies28.K28R022.datum159.translatedRoot Elkies28.K28R022.datum160.translatedRoot
    Elkies28.K28R022.datum158.exponent Elkies28.K28R022.datum159.exponent Elkies28.K28R022.datum160.exponent
    Elkies28.K28R022.datum158.root Elkies28.K28R022.datum159.root Elkies28.K28R022.datum160.root
    4573 4574 4575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum158 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum158 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum159 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum159 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum160 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum160 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134390) =
      [(4573, 2), (4574, 2), (4575, 2)])

/-- Fully split scalar CSR row 134391, above 45083. -/
theorem row_134391 : ordinaryPi (FullData.A.row (134391 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 45083) := ⟨Elkies28.K28R022.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134391 : Fin 149155) 45083
    Elkies28.K28R022.datum173.translatedRoot Elkies28.K28R022.datum174.translatedRoot Elkies28.K28R022.datum175.translatedRoot
    Elkies28.K28R022.datum173.exponent Elkies28.K28R022.datum174.exponent Elkies28.K28R022.datum175.exponent
    Elkies28.K28R022.datum173.root Elkies28.K28R022.datum174.root Elkies28.K28R022.datum175.root
    4588 4589 4590
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum173 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum173 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum174 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum174 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum175 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum175 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4590, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134391) =
      [(4588, 2), (4589, 2), (4590, 2)])

/-- Fully split scalar CSR row 134392, above 45121. -/
theorem row_134392 : ordinaryPi (FullData.A.row (134392 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 45121) := ⟨Elkies28.K28R022.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134392 : Fin 149155) 45121
    Elkies28.K28R022.datum177.translatedRoot Elkies28.K28R022.datum178.translatedRoot Elkies28.K28R022.datum179.translatedRoot
    Elkies28.K28R022.datum177.exponent Elkies28.K28R022.datum178.exponent Elkies28.K28R022.datum179.exponent
    Elkies28.K28R022.datum177.root Elkies28.K28R022.datum178.root Elkies28.K28R022.datum179.root
    4592 4593 4594
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum177 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum177 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum178 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum178 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum179 ∈ Elkies28.K28C022.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum179 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4594, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134392) =
      [(4592, 2), (4593, 2), (4594, 2)])

/-- Fully split scalar CSR row 134393, above 45289. -/
theorem row_134393 : ordinaryPi (FullData.A.row (134393 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 45289) := ⟨Elkies28.K28R022.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134393 : Fin 149155) 45289
    Elkies28.K28R022.datum191.translatedRoot Elkies28.K28R022.datum192.translatedRoot Elkies28.K28R022.datum193.translatedRoot
    Elkies28.K28R022.datum191.exponent Elkies28.K28R022.datum192.exponent Elkies28.K28R022.datum193.exponent
    Elkies28.K28R022.datum191.root Elkies28.K28R022.datum192.root Elkies28.K28R022.datum193.root
    4606 4607 4608
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum191 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum191 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum192 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum192 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum193 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum193 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4608, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134393) =
      [(4606, 2), (4607, 2), (4608, 2)])

/-- Fully split scalar CSR row 134394, above 45413. -/
theorem row_134394 : ordinaryPi (FullData.A.row (134394 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 45413) := ⟨Elkies28.K28R022.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134394 : Fin 149155) 45413
    Elkies28.K28R022.datum199.translatedRoot Elkies28.K28R023.datum000.translatedRoot Elkies28.K28R023.datum001.translatedRoot
    Elkies28.K28R022.datum199.exponent Elkies28.K28R023.datum000.exponent Elkies28.K28R023.datum001.exponent
    Elkies28.K28R022.datum199.root Elkies28.K28R023.datum000.root Elkies28.K28R023.datum001.root
    4614 4615 4616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum199 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum199 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum000 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum000 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum001 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum001 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134394) =
      [(4614, 2), (4615, 2), (4616, 2)])

/-- Fully split scalar CSR row 134395, above 45631. -/
theorem row_134395 : ordinaryPi (FullData.A.row (134395 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 45631) := ⟨Elkies28.K28R023.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134395 : Fin 149155) 45631
    Elkies28.K28R023.datum010.translatedRoot Elkies28.K28R023.datum011.translatedRoot Elkies28.K28R023.datum012.translatedRoot
    Elkies28.K28R023.datum010.exponent Elkies28.K28R023.datum011.exponent Elkies28.K28R023.datum012.exponent
    Elkies28.K28R023.datum010.root Elkies28.K28R023.datum011.root Elkies28.K28R023.datum012.root
    4625 4626 4627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum010 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum010 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum011 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum011 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum012 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum012 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134395) =
      [(4625, 2), (4626, 2), (4627, 2)])

/-- Fully split scalar CSR row 134396, above 45763. -/
theorem row_134396 : ordinaryPi (FullData.A.row (134396 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 45763) := ⟨Elkies28.K28R023.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134396 : Fin 149155) 45763
    Elkies28.K28R023.datum019.translatedRoot Elkies28.K28R023.datum020.translatedRoot Elkies28.K28R023.datum021.translatedRoot
    Elkies28.K28R023.datum019.exponent Elkies28.K28R023.datum020.exponent Elkies28.K28R023.datum021.exponent
    Elkies28.K28R023.datum019.root Elkies28.K28R023.datum020.root Elkies28.K28R023.datum021.root
    4634 4635 4636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum019 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum019 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum020 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum020 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum021 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum021 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134396) =
      [(4634, 2), (4635, 2), (4636, 2)])

/-- Fully split scalar CSR row 134397, above 45821. -/
theorem row_134397 : ordinaryPi (FullData.A.row (134397 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 45821) := ⟨Elkies28.K28R023.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134397 : Fin 149155) 45821
    Elkies28.K28R023.datum025.translatedRoot Elkies28.K28R023.datum026.translatedRoot Elkies28.K28R023.datum027.translatedRoot
    Elkies28.K28R023.datum025.exponent Elkies28.K28R023.datum026.exponent Elkies28.K28R023.datum027.exponent
    Elkies28.K28R023.datum025.root Elkies28.K28R023.datum026.root Elkies28.K28R023.datum027.root
    4640 4641 4642
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum025 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum025 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum026 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum026 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum027 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum027 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4642, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134397) =
      [(4640, 2), (4641, 2), (4642, 2)])

/-- Fully split scalar CSR row 134398, above 45863. -/
theorem row_134398 : ordinaryPi (FullData.A.row (134398 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 45863) := ⟨Elkies28.K28R023.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134398 : Fin 149155) 45863
    Elkies28.K28R023.datum033.translatedRoot Elkies28.K28R023.datum034.translatedRoot Elkies28.K28R023.datum035.translatedRoot
    Elkies28.K28R023.datum033.exponent Elkies28.K28R023.datum034.exponent Elkies28.K28R023.datum035.exponent
    Elkies28.K28R023.datum033.root Elkies28.K28R023.datum034.root Elkies28.K28R023.datum035.root
    4648 4649 4650
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum033 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum033 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum034 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum034 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum035 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum035 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4650, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134398) =
      [(4648, 2), (4649, 2), (4650, 2)])

/-- Fully split scalar CSR row 134399, above 45893. -/
theorem row_134399 : ordinaryPi (FullData.A.row (134399 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 45893) := ⟨Elkies28.K28R023.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134399 : Fin 149155) 45893
    Elkies28.K28R023.datum038.translatedRoot Elkies28.K28R023.datum039.translatedRoot Elkies28.K28R023.datum040.translatedRoot
    Elkies28.K28R023.datum038.exponent Elkies28.K28R023.datum039.exponent Elkies28.K28R023.datum040.exponent
    Elkies28.K28R023.datum038.root Elkies28.K28R023.datum039.root Elkies28.K28R023.datum040.root
    4653 4654 4655
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum038 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum038 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum039 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum039 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum040 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum040 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4655, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134399) =
      [(4653, 2), (4654, 2), (4655, 2)])

/-- Fully split scalar CSR row 134400, above 45943. -/
theorem row_134400 : ordinaryPi (FullData.A.row (134400 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 45943) := ⟨Elkies28.K28R023.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134400 : Fin 149155) 45943
    Elkies28.K28R023.datum041.translatedRoot Elkies28.K28R023.datum042.translatedRoot Elkies28.K28R023.datum043.translatedRoot
    Elkies28.K28R023.datum041.exponent Elkies28.K28R023.datum042.exponent Elkies28.K28R023.datum043.exponent
    Elkies28.K28R023.datum041.root Elkies28.K28R023.datum042.root Elkies28.K28R023.datum043.root
    4656 4657 4658
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum041 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum041 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum042 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum042 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum043 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum043 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4658, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134400) =
      [(4656, 2), (4657, 2), (4658, 2)])

/-- Fully split scalar CSR row 134401, above 45949. -/
theorem row_134401 : ordinaryPi (FullData.A.row (134401 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 45949) := ⟨Elkies28.K28R023.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134401 : Fin 149155) 45949
    Elkies28.K28R023.datum044.translatedRoot Elkies28.K28R023.datum045.translatedRoot Elkies28.K28R023.datum046.translatedRoot
    Elkies28.K28R023.datum044.exponent Elkies28.K28R023.datum045.exponent Elkies28.K28R023.datum046.exponent
    Elkies28.K28R023.datum044.root Elkies28.K28R023.datum045.root Elkies28.K28R023.datum046.root
    4659 4660 4661
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum044 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum044 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum045 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum045 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum046 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum046 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4661, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134401) =
      [(4659, 2), (4660, 2), (4661, 2)])

/-- Fully split scalar CSR row 134402, above 45953. -/
theorem row_134402 : ordinaryPi (FullData.A.row (134402 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 45953) := ⟨Elkies28.K28R023.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134402 : Fin 149155) 45953
    Elkies28.K28R023.datum047.translatedRoot Elkies28.K28R023.datum048.translatedRoot Elkies28.K28R023.datum049.translatedRoot
    Elkies28.K28R023.datum047.exponent Elkies28.K28R023.datum048.exponent Elkies28.K28R023.datum049.exponent
    Elkies28.K28R023.datum047.root Elkies28.K28R023.datum048.root Elkies28.K28R023.datum049.root
    4662 4663 4664
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum047 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum047 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum048 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum048 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum049 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum049 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4664, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134402) =
      [(4662, 2), (4663, 2), (4664, 2)])

/-- Fully split scalar CSR row 134403, above 45959. -/
theorem row_134403 : ordinaryPi (FullData.A.row (134403 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 45959) := ⟨Elkies28.K28R023.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134403 : Fin 149155) 45959
    Elkies28.K28R023.datum050.translatedRoot Elkies28.K28R023.datum051.translatedRoot Elkies28.K28R023.datum052.translatedRoot
    Elkies28.K28R023.datum050.exponent Elkies28.K28R023.datum051.exponent Elkies28.K28R023.datum052.exponent
    Elkies28.K28R023.datum050.root Elkies28.K28R023.datum051.root Elkies28.K28R023.datum052.root
    4665 4666 4667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum050 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum050 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum051 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum051 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum052 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum052 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134403) =
      [(4665, 2), (4666, 2), (4667, 2)])

/-- Fully split scalar CSR row 134404, above 46021. -/
theorem row_134404 : ordinaryPi (FullData.A.row (134404 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46021) := ⟨Elkies28.K28R023.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134404 : Fin 149155) 46021
    Elkies28.K28R023.datum056.translatedRoot Elkies28.K28R023.datum057.translatedRoot Elkies28.K28R023.datum058.translatedRoot
    Elkies28.K28R023.datum056.exponent Elkies28.K28R023.datum057.exponent Elkies28.K28R023.datum058.exponent
    Elkies28.K28R023.datum056.root Elkies28.K28R023.datum057.root Elkies28.K28R023.datum058.root
    4671 4672 4673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum056 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum056 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum057 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum057 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum058 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum058 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134404) =
      [(4671, 2), (4672, 2), (4673, 2)])

/-- Fully split scalar CSR row 134405, above 46073. -/
theorem row_134405 : ordinaryPi (FullData.A.row (134405 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46073) := ⟨Elkies28.K28R023.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134405 : Fin 149155) 46073
    Elkies28.K28R023.datum062.translatedRoot Elkies28.K28R023.datum063.translatedRoot Elkies28.K28R023.datum064.translatedRoot
    Elkies28.K28R023.datum062.exponent Elkies28.K28R023.datum063.exponent Elkies28.K28R023.datum064.exponent
    Elkies28.K28R023.datum062.root Elkies28.K28R023.datum063.root Elkies28.K28R023.datum064.root
    4677 4678 4679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum062 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum062 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum063 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum063 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum064 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum064 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134405) =
      [(4677, 2), (4678, 2), (4679, 2)])

/-- Fully split scalar CSR row 134406, above 46327. -/
theorem row_134406 : ordinaryPi (FullData.A.row (134406 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46327) := ⟨Elkies28.K28R023.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134406 : Fin 149155) 46327
    Elkies28.K28R023.datum076.translatedRoot Elkies28.K28R023.datum077.translatedRoot Elkies28.K28R023.datum078.translatedRoot
    Elkies28.K28R023.datum076.exponent Elkies28.K28R023.datum077.exponent Elkies28.K28R023.datum078.exponent
    Elkies28.K28R023.datum076.root Elkies28.K28R023.datum077.root Elkies28.K28R023.datum078.root
    4691 4692 4693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum076 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum076 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum077 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum077 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum078 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum078 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134406) =
      [(4691, 2), (4692, 2), (4693, 2)])

/-- Fully split scalar CSR row 134407, above 46337. -/
theorem row_134407 : ordinaryPi (FullData.A.row (134407 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46337) := ⟨Elkies28.K28R023.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134407 : Fin 149155) 46337
    Elkies28.K28R023.datum079.translatedRoot Elkies28.K28R023.datum080.translatedRoot Elkies28.K28R023.datum081.translatedRoot
    Elkies28.K28R023.datum079.exponent Elkies28.K28R023.datum080.exponent Elkies28.K28R023.datum081.exponent
    Elkies28.K28R023.datum079.root Elkies28.K28R023.datum080.root Elkies28.K28R023.datum081.root
    4694 4695 4696
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum079 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum079 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum080 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum080 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum081 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum081 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4696, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134407) =
      [(4694, 2), (4695, 2), (4696, 2)])

/-- Fully split scalar CSR row 134408, above 46441. -/
theorem row_134408 : ordinaryPi (FullData.A.row (134408 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46441) := ⟨Elkies28.K28R023.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134408 : Fin 149155) 46441
    Elkies28.K28R023.datum084.translatedRoot Elkies28.K28R023.datum085.translatedRoot Elkies28.K28R023.datum086.translatedRoot
    Elkies28.K28R023.datum084.exponent Elkies28.K28R023.datum085.exponent Elkies28.K28R023.datum086.exponent
    Elkies28.K28R023.datum084.root Elkies28.K28R023.datum085.root Elkies28.K28R023.datum086.root
    4699 4700 4701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum084 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum084 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum085 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum085 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum086 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum086 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134408) =
      [(4699, 2), (4700, 2), (4701, 2)])

/-- Fully split scalar CSR row 134409, above 46489. -/
theorem row_134409 : ordinaryPi (FullData.A.row (134409 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46489) := ⟨Elkies28.K28R023.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134409 : Fin 149155) 46489
    Elkies28.K28R023.datum089.translatedRoot Elkies28.K28R023.datum090.translatedRoot Elkies28.K28R023.datum091.translatedRoot
    Elkies28.K28R023.datum089.exponent Elkies28.K28R023.datum090.exponent Elkies28.K28R023.datum091.exponent
    Elkies28.K28R023.datum089.root Elkies28.K28R023.datum090.root Elkies28.K28R023.datum091.root
    4704 4705 4706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum089 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum089 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum090 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum090 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum091 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum091 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134409) =
      [(4704, 2), (4705, 2), (4706, 2)])

/-- Fully split scalar CSR row 134410, above 46499. -/
theorem row_134410 : ordinaryPi (FullData.A.row (134410 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46499) := ⟨Elkies28.K28R023.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134410 : Fin 149155) 46499
    Elkies28.K28R023.datum092.translatedRoot Elkies28.K28R023.datum093.translatedRoot Elkies28.K28R023.datum094.translatedRoot
    Elkies28.K28R023.datum092.exponent Elkies28.K28R023.datum093.exponent Elkies28.K28R023.datum094.exponent
    Elkies28.K28R023.datum092.root Elkies28.K28R023.datum093.root Elkies28.K28R023.datum094.root
    4707 4708 4709
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum092 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum092 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum093 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum093 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum094 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum094 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4709, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134410) =
      [(4707, 2), (4708, 2), (4709, 2)])

/-- Fully split scalar CSR row 134411, above 46507. -/
theorem row_134411 : ordinaryPi (FullData.A.row (134411 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46507) := ⟨Elkies28.K28R023.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134411 : Fin 149155) 46507
    Elkies28.K28R023.datum095.translatedRoot Elkies28.K28R023.datum096.translatedRoot Elkies28.K28R023.datum097.translatedRoot
    Elkies28.K28R023.datum095.exponent Elkies28.K28R023.datum096.exponent Elkies28.K28R023.datum097.exponent
    Elkies28.K28R023.datum095.root Elkies28.K28R023.datum096.root Elkies28.K28R023.datum097.root
    4710 4711 4712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum095 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum095 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum096 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum096 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum097 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum097 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134411) =
      [(4710, 2), (4711, 2), (4712, 2)])

/-- Fully split scalar CSR row 134412, above 46559. -/
theorem row_134412 : ordinaryPi (FullData.A.row (134412 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46559) := ⟨Elkies28.K28R023.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134412 : Fin 149155) 46559
    Elkies28.K28R023.datum100.translatedRoot Elkies28.K28R023.datum101.translatedRoot Elkies28.K28R023.datum102.translatedRoot
    Elkies28.K28R023.datum100.exponent Elkies28.K28R023.datum101.exponent Elkies28.K28R023.datum102.exponent
    Elkies28.K28R023.datum100.root Elkies28.K28R023.datum101.root Elkies28.K28R023.datum102.root
    4715 4716 4717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum100 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum100 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum101 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum101 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum102 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum102 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134412) =
      [(4715, 2), (4716, 2), (4717, 2)])

/-- Fully split scalar CSR row 134413, above 46649. -/
theorem row_134413 : ordinaryPi (FullData.A.row (134413 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46649) := ⟨Elkies28.K28R023.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134413 : Fin 149155) 46649
    Elkies28.K28R023.datum107.translatedRoot Elkies28.K28R023.datum108.translatedRoot Elkies28.K28R023.datum109.translatedRoot
    Elkies28.K28R023.datum107.exponent Elkies28.K28R023.datum108.exponent Elkies28.K28R023.datum109.exponent
    Elkies28.K28R023.datum107.root Elkies28.K28R023.datum108.root Elkies28.K28R023.datum109.root
    4722 4723 4724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum107 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum107 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum108 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum108 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum109 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum109 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134413) =
      [(4722, 2), (4723, 2), (4724, 2)])

/-- Fully split scalar CSR row 134414, above 46679. -/
theorem row_134414 : ordinaryPi (FullData.A.row (134414 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46679) := ⟨Elkies28.K28R023.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134414 : Fin 149155) 46679
    Elkies28.K28R023.datum111.translatedRoot Elkies28.K28R023.datum112.translatedRoot Elkies28.K28R023.datum113.translatedRoot
    Elkies28.K28R023.datum111.exponent Elkies28.K28R023.datum112.exponent Elkies28.K28R023.datum113.exponent
    Elkies28.K28R023.datum111.root Elkies28.K28R023.datum112.root Elkies28.K28R023.datum113.root
    4726 4727 4728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum111 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum111 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum112 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum112 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum113 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum113 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134414) =
      [(4726, 2), (4727, 2), (4728, 2)])

/-- Fully split scalar CSR row 134415, above 46703. -/
theorem row_134415 : ordinaryPi (FullData.A.row (134415 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46703) := ⟨Elkies28.K28R023.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134415 : Fin 149155) 46703
    Elkies28.K28R023.datum117.translatedRoot Elkies28.K28R023.datum118.translatedRoot Elkies28.K28R023.datum119.translatedRoot
    Elkies28.K28R023.datum117.exponent Elkies28.K28R023.datum118.exponent Elkies28.K28R023.datum119.exponent
    Elkies28.K28R023.datum117.root Elkies28.K28R023.datum118.root Elkies28.K28R023.datum119.root
    4732 4733 4734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum117 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum117 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum118 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum118 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum119 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum119 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134415) =
      [(4732, 2), (4733, 2), (4734, 2)])

/-- Fully split scalar CSR row 134416, above 46723. -/
theorem row_134416 : ordinaryPi (FullData.A.row (134416 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46723) := ⟨Elkies28.K28R023.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134416 : Fin 149155) 46723
    Elkies28.K28R023.datum120.translatedRoot Elkies28.K28R023.datum121.translatedRoot Elkies28.K28R023.datum122.translatedRoot
    Elkies28.K28R023.datum120.exponent Elkies28.K28R023.datum121.exponent Elkies28.K28R023.datum122.exponent
    Elkies28.K28R023.datum120.root Elkies28.K28R023.datum121.root Elkies28.K28R023.datum122.root
    4735 4736 4737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum120 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum120 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum121 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum121 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum122 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum122 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134416) =
      [(4735, 2), (4736, 2), (4737, 2)])

/-- Fully split scalar CSR row 134417, above 46771. -/
theorem row_134417 : ordinaryPi (FullData.A.row (134417 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46771) := ⟨Elkies28.K28R023.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134417 : Fin 149155) 46771
    Elkies28.K28R023.datum126.translatedRoot Elkies28.K28R023.datum127.translatedRoot Elkies28.K28R023.datum128.translatedRoot
    Elkies28.K28R023.datum126.exponent Elkies28.K28R023.datum127.exponent Elkies28.K28R023.datum128.exponent
    Elkies28.K28R023.datum126.root Elkies28.K28R023.datum127.root Elkies28.K28R023.datum128.root
    4741 4742 4743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum126 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum126 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum127 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum127 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum128 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum128 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134417) =
      [(4741, 2), (4742, 2), (4743, 2)])

/-- Fully split scalar CSR row 134418, above 46831. -/
theorem row_134418 : ordinaryPi (FullData.A.row (134418 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46831) := ⟨Elkies28.K28R023.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134418 : Fin 149155) 46831
    Elkies28.K28R023.datum133.translatedRoot Elkies28.K28R023.datum134.translatedRoot Elkies28.K28R023.datum135.translatedRoot
    Elkies28.K28R023.datum133.exponent Elkies28.K28R023.datum134.exponent Elkies28.K28R023.datum135.exponent
    Elkies28.K28R023.datum133.root Elkies28.K28R023.datum134.root Elkies28.K28R023.datum135.root
    4748 4749 4750
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum133 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum133 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum134 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum134 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum135 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum135 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4750, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134418) =
      [(4748, 2), (4749, 2), (4750, 2)])

/-- Fully split scalar CSR row 134419, above 46867. -/
theorem row_134419 : ordinaryPi (FullData.A.row (134419 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46867) := ⟨Elkies28.K28R023.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134419 : Fin 149155) 46867
    Elkies28.K28R023.datum137.translatedRoot Elkies28.K28R023.datum138.translatedRoot Elkies28.K28R023.datum139.translatedRoot
    Elkies28.K28R023.datum137.exponent Elkies28.K28R023.datum138.exponent Elkies28.K28R023.datum139.exponent
    Elkies28.K28R023.datum137.root Elkies28.K28R023.datum138.root Elkies28.K28R023.datum139.root
    4752 4753 4754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum137 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum137 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum138 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum138 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum139 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum139 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134419) =
      [(4752, 2), (4753, 2), (4754, 2)])

/-- Fully split scalar CSR row 134420, above 46919. -/
theorem row_134420 : ordinaryPi (FullData.A.row (134420 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46919) := ⟨Elkies28.K28R023.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134420 : Fin 149155) 46919
    Elkies28.K28R023.datum141.translatedRoot Elkies28.K28R023.datum142.translatedRoot Elkies28.K28R023.datum143.translatedRoot
    Elkies28.K28R023.datum141.exponent Elkies28.K28R023.datum142.exponent Elkies28.K28R023.datum143.exponent
    Elkies28.K28R023.datum141.root Elkies28.K28R023.datum142.root Elkies28.K28R023.datum143.root
    4756 4757 4758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum141 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum141 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum142 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum142 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum143 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum143 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134420) =
      [(4756, 2), (4757, 2), (4758, 2)])

/-- Fully split scalar CSR row 134421, above 46957. -/
theorem row_134421 : ordinaryPi (FullData.A.row (134421 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 46957) := ⟨Elkies28.K28R023.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134421 : Fin 149155) 46957
    Elkies28.K28R023.datum145.translatedRoot Elkies28.K28R023.datum146.translatedRoot Elkies28.K28R023.datum147.translatedRoot
    Elkies28.K28R023.datum145.exponent Elkies28.K28R023.datum146.exponent Elkies28.K28R023.datum147.exponent
    Elkies28.K28R023.datum145.root Elkies28.K28R023.datum146.root Elkies28.K28R023.datum147.root
    4760 4761 4762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum145 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum145 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum146 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum146 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum147 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum147 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134421) =
      [(4760, 2), (4761, 2), (4762, 2)])

/-- Fully split scalar CSR row 134422, above 47017. -/
theorem row_134422 : ordinaryPi (FullData.A.row (134422 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47017) := ⟨Elkies28.K28R023.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134422 : Fin 149155) 47017
    Elkies28.K28R023.datum149.translatedRoot Elkies28.K28R023.datum150.translatedRoot Elkies28.K28R023.datum151.translatedRoot
    Elkies28.K28R023.datum149.exponent Elkies28.K28R023.datum150.exponent Elkies28.K28R023.datum151.exponent
    Elkies28.K28R023.datum149.root Elkies28.K28R023.datum150.root Elkies28.K28R023.datum151.root
    4764 4765 4766
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum149 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum149 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum150 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum150 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum151 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum151 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4766, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134422) =
      [(4764, 2), (4765, 2), (4766, 2)])

/-- Fully split scalar CSR row 134423, above 47059. -/
theorem row_134423 : ordinaryPi (FullData.A.row (134423 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47059) := ⟨Elkies28.K28R023.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134423 : Fin 149155) 47059
    Elkies28.K28R023.datum154.translatedRoot Elkies28.K28R023.datum155.translatedRoot Elkies28.K28R023.datum156.translatedRoot
    Elkies28.K28R023.datum154.exponent Elkies28.K28R023.datum155.exponent Elkies28.K28R023.datum156.exponent
    Elkies28.K28R023.datum154.root Elkies28.K28R023.datum155.root Elkies28.K28R023.datum156.root
    4769 4770 4771
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum154 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum154 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum155 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum155 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum156 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum156 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4771, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134423) =
      [(4769, 2), (4770, 2), (4771, 2)])

/-- Fully split scalar CSR row 134424, above 47093. -/
theorem row_134424 : ordinaryPi (FullData.A.row (134424 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47093) := ⟨Elkies28.K28R023.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134424 : Fin 149155) 47093
    Elkies28.K28R023.datum158.translatedRoot Elkies28.K28R023.datum159.translatedRoot Elkies28.K28R023.datum160.translatedRoot
    Elkies28.K28R023.datum158.exponent Elkies28.K28R023.datum159.exponent Elkies28.K28R023.datum160.exponent
    Elkies28.K28R023.datum158.root Elkies28.K28R023.datum159.root Elkies28.K28R023.datum160.root
    4773 4774 4775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum158 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum158 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum159 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum159 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum160 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum160 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134424) =
      [(4773, 2), (4774, 2), (4775, 2)])

/-- Fully split scalar CSR row 134425, above 47221. -/
theorem row_134425 : ordinaryPi (FullData.A.row (134425 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47221) := ⟨Elkies28.K28R023.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134425 : Fin 149155) 47221
    Elkies28.K28R023.datum166.translatedRoot Elkies28.K28R023.datum167.translatedRoot Elkies28.K28R023.datum168.translatedRoot
    Elkies28.K28R023.datum166.exponent Elkies28.K28R023.datum167.exponent Elkies28.K28R023.datum168.exponent
    Elkies28.K28R023.datum166.root Elkies28.K28R023.datum167.root Elkies28.K28R023.datum168.root
    4781 4782 4783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum166 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum166 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum167 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum167 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum168 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum168 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134425) =
      [(4781, 2), (4782, 2), (4783, 2)])

/-- Fully split scalar CSR row 134426, above 47279. -/
theorem row_134426 : ordinaryPi (FullData.A.row (134426 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47279) := ⟨Elkies28.K28R023.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134426 : Fin 149155) 47279
    Elkies28.K28R023.datum172.translatedRoot Elkies28.K28R023.datum173.translatedRoot Elkies28.K28R023.datum174.translatedRoot
    Elkies28.K28R023.datum172.exponent Elkies28.K28R023.datum173.exponent Elkies28.K28R023.datum174.exponent
    Elkies28.K28R023.datum172.root Elkies28.K28R023.datum173.root Elkies28.K28R023.datum174.root
    4787 4788 4789
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum172 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum172 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum173 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum173 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum174 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum174 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4789, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134426) =
      [(4787, 2), (4788, 2), (4789, 2)])

/-- Fully split scalar CSR row 134427, above 47303. -/
theorem row_134427 : ordinaryPi (FullData.A.row (134427 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47303) := ⟨Elkies28.K28R023.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134427 : Fin 149155) 47303
    Elkies28.K28R023.datum176.translatedRoot Elkies28.K28R023.datum177.translatedRoot Elkies28.K28R023.datum178.translatedRoot
    Elkies28.K28R023.datum176.exponent Elkies28.K28R023.datum177.exponent Elkies28.K28R023.datum178.exponent
    Elkies28.K28R023.datum176.root Elkies28.K28R023.datum177.root Elkies28.K28R023.datum178.root
    4791 4792 4793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum176 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum176 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum177 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum177 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum178 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum178 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134427) =
      [(4791, 2), (4792, 2), (4793, 2)])

/-- Fully split scalar CSR row 134428, above 47387. -/
theorem row_134428 : ordinaryPi (FullData.A.row (134428 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47387) := ⟨Elkies28.K28R023.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134428 : Fin 149155) 47387
    Elkies28.K28R023.datum182.translatedRoot Elkies28.K28R023.datum183.translatedRoot Elkies28.K28R023.datum184.translatedRoot
    Elkies28.K28R023.datum182.exponent Elkies28.K28R023.datum183.exponent Elkies28.K28R023.datum184.exponent
    Elkies28.K28R023.datum182.root Elkies28.K28R023.datum183.root Elkies28.K28R023.datum184.root
    4797 4798 4799
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum182 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum182 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum183 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum183 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum184 ∈ Elkies28.K28C023.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum184 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4799, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134428) =
      [(4797, 2), (4798, 2), (4799, 2)])

/-- Fully split scalar CSR row 134429, above 47497. -/
theorem row_134429 : ordinaryPi (FullData.A.row (134429 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47497) := ⟨Elkies28.K28R023.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134429 : Fin 149155) 47497
    Elkies28.K28R023.datum188.translatedRoot Elkies28.K28R023.datum189.translatedRoot Elkies28.K28R023.datum190.translatedRoot
    Elkies28.K28R023.datum188.exponent Elkies28.K28R023.datum189.exponent Elkies28.K28R023.datum190.exponent
    Elkies28.K28R023.datum188.root Elkies28.K28R023.datum189.root Elkies28.K28R023.datum190.root
    4803 4804 4805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum188 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum188 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum189 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum189 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum190 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum190 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134429) =
      [(4803, 2), (4804, 2), (4805, 2)])

/-- Fully split scalar CSR row 134430, above 47581. -/
theorem row_134430 : ordinaryPi (FullData.A.row (134430 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47581) := ⟨Elkies28.K28R023.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134430 : Fin 149155) 47581
    Elkies28.K28R023.datum195.translatedRoot Elkies28.K28R023.datum196.translatedRoot Elkies28.K28R023.datum197.translatedRoot
    Elkies28.K28R023.datum195.exponent Elkies28.K28R023.datum196.exponent Elkies28.K28R023.datum197.exponent
    Elkies28.K28R023.datum195.root Elkies28.K28R023.datum196.root Elkies28.K28R023.datum197.root
    4810 4811 4812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum195 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum195 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum196 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum196 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum197 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum197 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134430) =
      [(4810, 2), (4811, 2), (4812, 2)])

/-- Fully split scalar CSR row 134431, above 47591. -/
theorem row_134431 : ordinaryPi (FullData.A.row (134431 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47591) := ⟨Elkies28.K28R023.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134431 : Fin 149155) 47591
    Elkies28.K28R023.datum198.translatedRoot Elkies28.K28R023.datum199.translatedRoot Elkies28.K28R024.datum000.translatedRoot
    Elkies28.K28R023.datum198.exponent Elkies28.K28R023.datum199.exponent Elkies28.K28R024.datum000.exponent
    Elkies28.K28R023.datum198.root Elkies28.K28R023.datum199.root Elkies28.K28R024.datum000.root
    4813 4814 4815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum198 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum198 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum199 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum199 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum000 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum000 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134431) =
      [(4813, 2), (4814, 2), (4815, 2)])

/-- Fully split scalar CSR row 134432, above 47609. -/
theorem row_134432 : ordinaryPi (FullData.A.row (134432 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47609) := ⟨Elkies28.K28R024.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134432 : Fin 149155) 47609
    Elkies28.K28R024.datum001.translatedRoot Elkies28.K28R024.datum002.translatedRoot Elkies28.K28R024.datum003.translatedRoot
    Elkies28.K28R024.datum001.exponent Elkies28.K28R024.datum002.exponent Elkies28.K28R024.datum003.exponent
    Elkies28.K28R024.datum001.root Elkies28.K28R024.datum002.root Elkies28.K28R024.datum003.root
    4816 4817 4818
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum001 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum001 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum002 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum002 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum003 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum003 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4818, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134432) =
      [(4816, 2), (4817, 2), (4818, 2)])

/-- Fully split scalar CSR row 134433, above 47653. -/
theorem row_134433 : ordinaryPi (FullData.A.row (134433 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47653) := ⟨Elkies28.K28R024.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134433 : Fin 149155) 47653
    Elkies28.K28R024.datum006.translatedRoot Elkies28.K28R024.datum007.translatedRoot Elkies28.K28R024.datum008.translatedRoot
    Elkies28.K28R024.datum006.exponent Elkies28.K28R024.datum007.exponent Elkies28.K28R024.datum008.exponent
    Elkies28.K28R024.datum006.root Elkies28.K28R024.datum007.root Elkies28.K28R024.datum008.root
    4821 4822 4823
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum006 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum006 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum007 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum007 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum008 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum008 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4823, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134433) =
      [(4821, 2), (4822, 2), (4823, 2)])

/-- Fully split scalar CSR row 134434, above 47701. -/
theorem row_134434 : ordinaryPi (FullData.A.row (134434 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47701) := ⟨Elkies28.K28R024.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134434 : Fin 149155) 47701
    Elkies28.K28R024.datum013.translatedRoot Elkies28.K28R024.datum014.translatedRoot Elkies28.K28R024.datum015.translatedRoot
    Elkies28.K28R024.datum013.exponent Elkies28.K28R024.datum014.exponent Elkies28.K28R024.datum015.exponent
    Elkies28.K28R024.datum013.root Elkies28.K28R024.datum014.root Elkies28.K28R024.datum015.root
    4828 4829 4830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum013 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum013 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum014 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum014 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum015 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum015 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134434) =
      [(4828, 2), (4829, 2), (4830, 2)])

/-- Fully split scalar CSR row 134435, above 47741. -/
theorem row_134435 : ordinaryPi (FullData.A.row (134435 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47741) := ⟨Elkies28.K28R024.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134435 : Fin 149155) 47741
    Elkies28.K28R024.datum018.translatedRoot Elkies28.K28R024.datum019.translatedRoot Elkies28.K28R024.datum020.translatedRoot
    Elkies28.K28R024.datum018.exponent Elkies28.K28R024.datum019.exponent Elkies28.K28R024.datum020.exponent
    Elkies28.K28R024.datum018.root Elkies28.K28R024.datum019.root Elkies28.K28R024.datum020.root
    4833 4834 4835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum018 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum018 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum019 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum019 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum020 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum020 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134435) =
      [(4833, 2), (4834, 2), (4835, 2)])

/-- Fully split scalar CSR row 134436, above 47777. -/
theorem row_134436 : ordinaryPi (FullData.A.row (134436 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47777) := ⟨Elkies28.K28R024.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134436 : Fin 149155) 47777
    Elkies28.K28R024.datum021.translatedRoot Elkies28.K28R024.datum022.translatedRoot Elkies28.K28R024.datum023.translatedRoot
    Elkies28.K28R024.datum021.exponent Elkies28.K28R024.datum022.exponent Elkies28.K28R024.datum023.exponent
    Elkies28.K28R024.datum021.root Elkies28.K28R024.datum022.root Elkies28.K28R024.datum023.root
    4836 4837 4838
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum021 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum021 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum022 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum022 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum023 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum023 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4838, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134436) =
      [(4836, 2), (4837, 2), (4838, 2)])

/-- Fully split scalar CSR row 134437, above 47791. -/
theorem row_134437 : ordinaryPi (FullData.A.row (134437 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47791) := ⟨Elkies28.K28R024.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134437 : Fin 149155) 47791
    Elkies28.K28R024.datum024.translatedRoot Elkies28.K28R024.datum025.translatedRoot Elkies28.K28R024.datum026.translatedRoot
    Elkies28.K28R024.datum024.exponent Elkies28.K28R024.datum025.exponent Elkies28.K28R024.datum026.exponent
    Elkies28.K28R024.datum024.root Elkies28.K28R024.datum025.root Elkies28.K28R024.datum026.root
    4839 4840 4841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum024 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum024 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum025 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum025 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum026 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum026 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134437) =
      [(4839, 2), (4840, 2), (4841, 2)])

/-- Fully split scalar CSR row 134438, above 47797. -/
theorem row_134438 : ordinaryPi (FullData.A.row (134438 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47797) := ⟨Elkies28.K28R024.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134438 : Fin 149155) 47797
    Elkies28.K28R024.datum027.translatedRoot Elkies28.K28R024.datum028.translatedRoot Elkies28.K28R024.datum029.translatedRoot
    Elkies28.K28R024.datum027.exponent Elkies28.K28R024.datum028.exponent Elkies28.K28R024.datum029.exponent
    Elkies28.K28R024.datum027.root Elkies28.K28R024.datum028.root Elkies28.K28R024.datum029.root
    4842 4843 4844
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum027 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum027 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum028 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum028 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum029 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum029 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4844, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134438) =
      [(4842, 2), (4843, 2), (4844, 2)])

/-- Fully split scalar CSR row 134439, above 47933. -/
theorem row_134439 : ordinaryPi (FullData.A.row (134439 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47933) := ⟨Elkies28.K28R024.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134439 : Fin 149155) 47933
    Elkies28.K28R024.datum039.translatedRoot Elkies28.K28R024.datum040.translatedRoot Elkies28.K28R024.datum041.translatedRoot
    Elkies28.K28R024.datum039.exponent Elkies28.K28R024.datum040.exponent Elkies28.K28R024.datum041.exponent
    Elkies28.K28R024.datum039.root Elkies28.K28R024.datum040.root Elkies28.K28R024.datum041.root
    4854 4855 4856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum039 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum039 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum040 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum040 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum041 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum041 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134439) =
      [(4854, 2), (4855, 2), (4856, 2)])

/-- Fully split scalar CSR row 134440, above 47951. -/
theorem row_134440 : ordinaryPi (FullData.A.row (134440 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47951) := ⟨Elkies28.K28R024.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134440 : Fin 149155) 47951
    Elkies28.K28R024.datum043.translatedRoot Elkies28.K28R024.datum044.translatedRoot Elkies28.K28R024.datum045.translatedRoot
    Elkies28.K28R024.datum043.exponent Elkies28.K28R024.datum044.exponent Elkies28.K28R024.datum045.exponent
    Elkies28.K28R024.datum043.root Elkies28.K28R024.datum044.root Elkies28.K28R024.datum045.root
    4858 4859 4860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum043 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum043 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum044 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum044 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum045 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum045 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134440) =
      [(4858, 2), (4859, 2), (4860, 2)])

/-- Fully split scalar CSR row 134441, above 47977. -/
theorem row_134441 : ordinaryPi (FullData.A.row (134441 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 47977) := ⟨Elkies28.K28R024.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134441 : Fin 149155) 47977
    Elkies28.K28R024.datum048.translatedRoot Elkies28.K28R024.datum049.translatedRoot Elkies28.K28R024.datum050.translatedRoot
    Elkies28.K28R024.datum048.exponent Elkies28.K28R024.datum049.exponent Elkies28.K28R024.datum050.exponent
    Elkies28.K28R024.datum048.root Elkies28.K28R024.datum049.root Elkies28.K28R024.datum050.root
    4863 4864 4865
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum048 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum048 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum049 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum049 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum050 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum050 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4865, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134441) =
      [(4863, 2), (4864, 2), (4865, 2)])

/-- Fully split scalar CSR row 134442, above 48023. -/
theorem row_134442 : ordinaryPi (FullData.A.row (134442 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 48023) := ⟨Elkies28.K28R024.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134442 : Fin 149155) 48023
    Elkies28.K28R024.datum053.translatedRoot Elkies28.K28R024.datum054.translatedRoot Elkies28.K28R024.datum055.translatedRoot
    Elkies28.K28R024.datum053.exponent Elkies28.K28R024.datum054.exponent Elkies28.K28R024.datum055.exponent
    Elkies28.K28R024.datum053.root Elkies28.K28R024.datum054.root Elkies28.K28R024.datum055.root
    4868 4869 4870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum053 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum053 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum054 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum054 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum055 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum055 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134442) =
      [(4868, 2), (4869, 2), (4870, 2)])

/-- Fully split scalar CSR row 134443, above 48197. -/
theorem row_134443 : ordinaryPi (FullData.A.row (134443 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 48197) := ⟨Elkies28.K28R024.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134443 : Fin 149155) 48197
    Elkies28.K28R024.datum065.translatedRoot Elkies28.K28R024.datum066.translatedRoot Elkies28.K28R024.datum067.translatedRoot
    Elkies28.K28R024.datum065.exponent Elkies28.K28R024.datum066.exponent Elkies28.K28R024.datum067.exponent
    Elkies28.K28R024.datum065.root Elkies28.K28R024.datum066.root Elkies28.K28R024.datum067.root
    4880 4881 4882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum065 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum065 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum066 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum066 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum067 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum067 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134443) =
      [(4880, 2), (4881, 2), (4882, 2)])

/-- Fully split scalar CSR row 134444, above 48239. -/
theorem row_134444 : ordinaryPi (FullData.A.row (134444 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 48239) := ⟨Elkies28.K28R024.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134444 : Fin 149155) 48239
    Elkies28.K28R024.datum069.translatedRoot Elkies28.K28R024.datum070.translatedRoot Elkies28.K28R024.datum071.translatedRoot
    Elkies28.K28R024.datum069.exponent Elkies28.K28R024.datum070.exponent Elkies28.K28R024.datum071.exponent
    Elkies28.K28R024.datum069.root Elkies28.K28R024.datum070.root Elkies28.K28R024.datum071.root
    4884 4885 4886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum069 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum069 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum070 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum070 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum071 ∈ Elkies28.K28C024.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum071 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134444) =
      [(4884, 2), (4885, 2), (4886, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
