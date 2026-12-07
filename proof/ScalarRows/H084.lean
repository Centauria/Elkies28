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
/-- Fully split scalar CSR row 142046, above 617339. -/
theorem row_142046 : ordinaryPi (FullData.A.row (142046 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617339) := ⟨Elkies28.K28Z002.datum890.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142046 : Fin 149155) 617339
    Elkies28.K28Z002.datum890.translatedRoot Elkies28.K28Z002.datum891.translatedRoot Elkies28.K28Z002.datum892.translatedRoot
    Elkies28.K28Z002.datum890.exponent Elkies28.K28Z002.datum891.exponent Elkies28.K28Z002.datum892.exponent
    Elkies28.K28Z002.datum890.root Elkies28.K28Z002.datum891.root Elkies28.K28Z002.datum892.root
    50307 50308 50309
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum890 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum890 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum890 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum891 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum891 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum891 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum892 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum892 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum892 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50309, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142046) =
      [(50307, 2), (50308, 2), (50309, 2)])

/-- Fully split scalar CSR row 142047, above 617341. -/
theorem row_142047 : ordinaryPi (FullData.A.row (142047 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617341) := ⟨Elkies28.K28Z002.datum893.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142047 : Fin 149155) 617341
    Elkies28.K28Z002.datum893.translatedRoot Elkies28.K28Z002.datum894.translatedRoot Elkies28.K28Z002.datum895.translatedRoot
    Elkies28.K28Z002.datum893.exponent Elkies28.K28Z002.datum894.exponent Elkies28.K28Z002.datum895.exponent
    Elkies28.K28Z002.datum893.root Elkies28.K28Z002.datum894.root Elkies28.K28Z002.datum895.root
    50310 50311 50312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum893 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum893 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum893 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum894 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum894 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum894 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum895 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum895 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum895 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142047) =
      [(50310, 2), (50311, 2), (50312, 2)])

/-- Fully split scalar CSR row 142048, above 617363. -/
theorem row_142048 : ordinaryPi (FullData.A.row (142048 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617363) := ⟨Elkies28.K28Z002.datum897.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142048 : Fin 149155) 617363
    Elkies28.K28Z002.datum897.translatedRoot Elkies28.K28Z002.datum898.translatedRoot Elkies28.K28Z002.datum899.translatedRoot
    Elkies28.K28Z002.datum897.exponent Elkies28.K28Z002.datum898.exponent Elkies28.K28Z002.datum899.exponent
    Elkies28.K28Z002.datum897.root Elkies28.K28Z002.datum898.root Elkies28.K28Z002.datum899.root
    50314 50315 50316
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum897 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum897 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum897 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum898 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum898 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum898 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum899 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum899 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum899 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50316, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142048) =
      [(50314, 2), (50315, 2), (50316, 2)])

/-- Fully split scalar CSR row 142049, above 617369. -/
theorem row_142049 : ordinaryPi (FullData.A.row (142049 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617369) := ⟨Elkies28.K28Z002.datum900.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142049 : Fin 149155) 617369
    Elkies28.K28Z002.datum900.translatedRoot Elkies28.K28Z002.datum901.translatedRoot Elkies28.K28Z002.datum902.translatedRoot
    Elkies28.K28Z002.datum900.exponent Elkies28.K28Z002.datum901.exponent Elkies28.K28Z002.datum902.exponent
    Elkies28.K28Z002.datum900.root Elkies28.K28Z002.datum901.root Elkies28.K28Z002.datum902.root
    50317 50318 50319
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum900 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum900 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum900 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum901 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum901 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum901 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum902 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum902 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum902 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50319, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142049) =
      [(50317, 2), (50318, 2), (50319, 2)])

/-- Fully split scalar CSR row 142050, above 617411. -/
theorem row_142050 : ordinaryPi (FullData.A.row (142050 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617411) := ⟨Elkies28.K28Z002.datum905.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142050 : Fin 149155) 617411
    Elkies28.K28Z002.datum905.translatedRoot Elkies28.K28Z002.datum906.translatedRoot Elkies28.K28Z002.datum907.translatedRoot
    Elkies28.K28Z002.datum905.exponent Elkies28.K28Z002.datum906.exponent Elkies28.K28Z002.datum907.exponent
    Elkies28.K28Z002.datum905.root Elkies28.K28Z002.datum906.root Elkies28.K28Z002.datum907.root
    50322 50323 50324
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum905 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum905 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum905 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum906 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum906 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum906 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum907 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum907 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum907 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50324, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142050) =
      [(50322, 2), (50323, 2), (50324, 2)])

/-- Fully split scalar CSR row 142051, above 617531. -/
theorem row_142051 : ordinaryPi (FullData.A.row (142051 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617531) := ⟨Elkies28.K28Z002.datum913.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142051 : Fin 149155) 617531
    Elkies28.K28Z002.datum913.translatedRoot Elkies28.K28Z002.datum914.translatedRoot Elkies28.K28Z002.datum915.translatedRoot
    Elkies28.K28Z002.datum913.exponent Elkies28.K28Z002.datum914.exponent Elkies28.K28Z002.datum915.exponent
    Elkies28.K28Z002.datum913.root Elkies28.K28Z002.datum914.root Elkies28.K28Z002.datum915.root
    50330 50331 50332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum913 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum913 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum913 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum914 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum914 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum914 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum915 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum915 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum915 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142051) =
      [(50330, 2), (50331, 2), (50332, 2)])

/-- Fully split scalar CSR row 142052, above 617677. -/
theorem row_142052 : ordinaryPi (FullData.A.row (142052 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617677) := ⟨Elkies28.K28Z002.datum920.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142052 : Fin 149155) 617677
    Elkies28.K28Z002.datum920.translatedRoot Elkies28.K28Z002.datum921.translatedRoot Elkies28.K28Z002.datum922.translatedRoot
    Elkies28.K28Z002.datum920.exponent Elkies28.K28Z002.datum921.exponent Elkies28.K28Z002.datum922.exponent
    Elkies28.K28Z002.datum920.root Elkies28.K28Z002.datum921.root Elkies28.K28Z002.datum922.root
    50337 50338 50339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum920 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum920 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum920 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum921 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum921 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum921 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum922 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum922 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum922 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142052) =
      [(50337, 2), (50338, 2), (50339, 2)])

/-- Fully split scalar CSR row 142053, above 617681. -/
theorem row_142053 : ordinaryPi (FullData.A.row (142053 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617681) := ⟨Elkies28.K28Z002.datum923.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142053 : Fin 149155) 617681
    Elkies28.K28Z002.datum923.translatedRoot Elkies28.K28Z002.datum924.translatedRoot Elkies28.K28Z002.datum925.translatedRoot
    Elkies28.K28Z002.datum923.exponent Elkies28.K28Z002.datum924.exponent Elkies28.K28Z002.datum925.exponent
    Elkies28.K28Z002.datum923.root Elkies28.K28Z002.datum924.root Elkies28.K28Z002.datum925.root
    50340 50341 50342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum923 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum923 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum923 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum924 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum924 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum924 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum925 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum925 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum925 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142053) =
      [(50340, 2), (50341, 2), (50342, 2)])

/-- Fully split scalar CSR row 142054, above 617699. -/
theorem row_142054 : ordinaryPi (FullData.A.row (142054 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617699) := ⟨Elkies28.K28Z002.datum928.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142054 : Fin 149155) 617699
    Elkies28.K28Z002.datum928.translatedRoot Elkies28.K28Z002.datum929.translatedRoot Elkies28.K28Z002.datum930.translatedRoot
    Elkies28.K28Z002.datum928.exponent Elkies28.K28Z002.datum929.exponent Elkies28.K28Z002.datum930.exponent
    Elkies28.K28Z002.datum928.root Elkies28.K28Z002.datum929.root Elkies28.K28Z002.datum930.root
    50345 50346 50347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum928 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum928 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum928 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum929 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum929 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum929 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum930 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum930 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum930 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142054) =
      [(50345, 2), (50346, 2), (50347, 2)])

/-- Fully split scalar CSR row 142055, above 617843. -/
theorem row_142055 : ordinaryPi (FullData.A.row (142055 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617843) := ⟨Elkies28.K28Z002.datum940.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142055 : Fin 149155) 617843
    Elkies28.K28Z002.datum940.translatedRoot Elkies28.K28Z002.datum941.translatedRoot Elkies28.K28Z002.datum942.translatedRoot
    Elkies28.K28Z002.datum940.exponent Elkies28.K28Z002.datum941.exponent Elkies28.K28Z002.datum942.exponent
    Elkies28.K28Z002.datum940.root Elkies28.K28Z002.datum941.root Elkies28.K28Z002.datum942.root
    50357 50358 50359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum940 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum940 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum940 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum941 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum941 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum941 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum942 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum942 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum942 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142055) =
      [(50357, 2), (50358, 2), (50359, 2)])

/-- Fully split scalar CSR row 142056, above 617873. -/
theorem row_142056 : ordinaryPi (FullData.A.row (142056 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617873) := ⟨Elkies28.K28Z002.datum944.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142056 : Fin 149155) 617873
    Elkies28.K28Z002.datum944.translatedRoot Elkies28.K28Z002.datum945.translatedRoot Elkies28.K28Z002.datum946.translatedRoot
    Elkies28.K28Z002.datum944.exponent Elkies28.K28Z002.datum945.exponent Elkies28.K28Z002.datum946.exponent
    Elkies28.K28Z002.datum944.root Elkies28.K28Z002.datum945.root Elkies28.K28Z002.datum946.root
    50361 50362 50363
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum944 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum944 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum944 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum945 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum945 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum945 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum946 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum946 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum946 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50363, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142056) =
      [(50361, 2), (50362, 2), (50363, 2)])

/-- Fully split scalar CSR row 142057, above 617959. -/
theorem row_142057 : ordinaryPi (FullData.A.row (142057 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617959) := ⟨Elkies28.K28Z002.datum951.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142057 : Fin 149155) 617959
    Elkies28.K28Z002.datum951.translatedRoot Elkies28.K28Z002.datum952.translatedRoot Elkies28.K28Z002.datum953.translatedRoot
    Elkies28.K28Z002.datum951.exponent Elkies28.K28Z002.datum952.exponent Elkies28.K28Z002.datum953.exponent
    Elkies28.K28Z002.datum951.root Elkies28.K28Z002.datum952.root Elkies28.K28Z002.datum953.root
    50368 50369 50370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum951 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum951 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum951 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum952 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum952 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum952 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum953 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum953 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum953 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142057) =
      [(50368, 2), (50369, 2), (50370, 2)])

/-- Fully split scalar CSR row 142058, above 618029. -/
theorem row_142058 : ordinaryPi (FullData.A.row (142058 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 618029) := ⟨Elkies28.K28Z002.datum957.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142058 : Fin 149155) 618029
    Elkies28.K28Z002.datum957.translatedRoot Elkies28.K28Z002.datum958.translatedRoot Elkies28.K28Z002.datum959.translatedRoot
    Elkies28.K28Z002.datum957.exponent Elkies28.K28Z002.datum958.exponent Elkies28.K28Z002.datum959.exponent
    Elkies28.K28Z002.datum957.root Elkies28.K28Z002.datum958.root Elkies28.K28Z002.datum959.root
    50374 50375 50376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum957 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum957 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum957 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum958 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum958 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum958 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum959 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum959 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum959 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142058) =
      [(50374, 2), (50375, 2), (50376, 2)])

/-- Fully split scalar CSR row 142059, above 618031. -/
theorem row_142059 : ordinaryPi (FullData.A.row (142059 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 618031) := ⟨Elkies28.K28Z002.datum960.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142059 : Fin 149155) 618031
    Elkies28.K28Z002.datum960.translatedRoot Elkies28.K28Z002.datum961.translatedRoot Elkies28.K28Z002.datum962.translatedRoot
    Elkies28.K28Z002.datum960.exponent Elkies28.K28Z002.datum961.exponent Elkies28.K28Z002.datum962.exponent
    Elkies28.K28Z002.datum960.root Elkies28.K28Z002.datum961.root Elkies28.K28Z002.datum962.root
    50377 50378 50379
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum960 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum960 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum960 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum961 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum961 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum961 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum962 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum962 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum962 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50379, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142059) =
      [(50377, 2), (50378, 2), (50379, 2)])

/-- Fully split scalar CSR row 142060, above 618119. -/
theorem row_142060 : ordinaryPi (FullData.A.row (142060 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 618119) := ⟨Elkies28.K28Z002.datum964.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142060 : Fin 149155) 618119
    Elkies28.K28Z002.datum964.translatedRoot Elkies28.K28Z002.datum965.translatedRoot Elkies28.K28Z002.datum966.translatedRoot
    Elkies28.K28Z002.datum964.exponent Elkies28.K28Z002.datum965.exponent Elkies28.K28Z002.datum966.exponent
    Elkies28.K28Z002.datum964.root Elkies28.K28Z002.datum965.root Elkies28.K28Z002.datum966.root
    50381 50382 50383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum964 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum964 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum964 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum965 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum965 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum965 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum966 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum966 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum966 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142060) =
      [(50381, 2), (50382, 2), (50383, 2)])

/-- Fully split scalar CSR row 142061, above 618253. -/
theorem row_142061 : ordinaryPi (FullData.A.row (142061 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 618253) := ⟨Elkies28.K28Z002.datum971.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142061 : Fin 149155) 618253
    Elkies28.K28Z002.datum971.translatedRoot Elkies28.K28Z002.datum972.translatedRoot Elkies28.K28Z002.datum973.translatedRoot
    Elkies28.K28Z002.datum971.exponent Elkies28.K28Z002.datum972.exponent Elkies28.K28Z002.datum973.exponent
    Elkies28.K28Z002.datum971.root Elkies28.K28Z002.datum972.root Elkies28.K28Z002.datum973.root
    50388 50389 50390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum971 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum971 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum971 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum972 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum972 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum972 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum973 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum973 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum973 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142061) =
      [(50388, 2), (50389, 2), (50390, 2)])

/-- Fully split scalar CSR row 142062, above 618271. -/
theorem row_142062 : ordinaryPi (FullData.A.row (142062 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 618271) := ⟨Elkies28.K28Z002.datum975.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142062 : Fin 149155) 618271
    Elkies28.K28Z002.datum975.translatedRoot Elkies28.K28Z002.datum976.translatedRoot Elkies28.K28Z002.datum977.translatedRoot
    Elkies28.K28Z002.datum975.exponent Elkies28.K28Z002.datum976.exponent Elkies28.K28Z002.datum977.exponent
    Elkies28.K28Z002.datum975.root Elkies28.K28Z002.datum976.root Elkies28.K28Z002.datum977.root
    50392 50393 50394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum975 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum975 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum975 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum976 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum976 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum976 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum977 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum977 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum977 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142062) =
      [(50392, 2), (50393, 2), (50394, 2)])

/-- Fully split scalar CSR row 142063, above 618407. -/
theorem row_142063 : ordinaryPi (FullData.A.row (142063 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 618407) := ⟨Elkies28.K28Z002.datum982.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142063 : Fin 149155) 618407
    Elkies28.K28Z002.datum982.translatedRoot Elkies28.K28Z002.datum983.translatedRoot Elkies28.K28Z002.datum984.translatedRoot
    Elkies28.K28Z002.datum982.exponent Elkies28.K28Z002.datum983.exponent Elkies28.K28Z002.datum984.exponent
    Elkies28.K28Z002.datum982.root Elkies28.K28Z002.datum983.root Elkies28.K28Z002.datum984.root
    50399 50400 50401
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum982 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum982 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum982 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum983 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum983 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum983 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum984 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum984 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum984 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50401, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142063) =
      [(50399, 2), (50400, 2), (50401, 2)])

/-- Fully split scalar CSR row 142064, above 618421. -/
theorem row_142064 : ordinaryPi (FullData.A.row (142064 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 618421) := ⟨Elkies28.K28Z002.datum986.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142064 : Fin 149155) 618421
    Elkies28.K28Z002.datum986.translatedRoot Elkies28.K28Z002.datum987.translatedRoot Elkies28.K28Z002.datum988.translatedRoot
    Elkies28.K28Z002.datum986.exponent Elkies28.K28Z002.datum987.exponent Elkies28.K28Z002.datum988.exponent
    Elkies28.K28Z002.datum986.root Elkies28.K28Z002.datum987.root Elkies28.K28Z002.datum988.root
    50403 50404 50405
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum986 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum986 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum986 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum987 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum987 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum987 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum988 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum988 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum988 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50405, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142064) =
      [(50403, 2), (50404, 2), (50405, 2)])

/-- Fully split scalar CSR row 142065, above 618437. -/
theorem row_142065 : ordinaryPi (FullData.A.row (142065 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 618437) := ⟨Elkies28.K28Z002.datum989.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142065 : Fin 149155) 618437
    Elkies28.K28Z002.datum989.translatedRoot Elkies28.K28Z002.datum990.translatedRoot Elkies28.K28Z002.datum991.translatedRoot
    Elkies28.K28Z002.datum989.exponent Elkies28.K28Z002.datum990.exponent Elkies28.K28Z002.datum991.exponent
    Elkies28.K28Z002.datum989.root Elkies28.K28Z002.datum990.root Elkies28.K28Z002.datum991.root
    50406 50407 50408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum989 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum989 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum989 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum990 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum990 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum990 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum991 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum991 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum991 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142065) =
      [(50406, 2), (50407, 2), (50408, 2)])

/-- Fully split scalar CSR row 142066, above 618547. -/
theorem row_142066 : ordinaryPi (FullData.A.row (142066 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 618547) := ⟨Elkies28.K28Z002.datum993.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142066 : Fin 149155) 618547
    Elkies28.K28Z002.datum993.translatedRoot Elkies28.K28Z002.datum994.translatedRoot Elkies28.K28Z002.datum995.translatedRoot
    Elkies28.K28Z002.datum993.exponent Elkies28.K28Z002.datum994.exponent Elkies28.K28Z002.datum995.exponent
    Elkies28.K28Z002.datum993.root Elkies28.K28Z002.datum994.root Elkies28.K28Z002.datum995.root
    50410 50411 50412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum993 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum993 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum993 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum994 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum994 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum994 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum995 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum995 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum995 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142066) =
      [(50410, 2), (50411, 2), (50412, 2)])

/-- Fully split scalar CSR row 142067, above 618581. -/
theorem row_142067 : ordinaryPi (FullData.A.row (142067 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 618581) := ⟨Elkies28.K28Z002.datum998.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142067 : Fin 149155) 618581
    Elkies28.K28Z002.datum998.translatedRoot Elkies28.K28Z002.datum999.translatedRoot Elkies28.K28Z003.datum000.translatedRoot
    Elkies28.K28Z002.datum998.exponent Elkies28.K28Z002.datum999.exponent Elkies28.K28Z003.datum000.exponent
    Elkies28.K28Z002.datum998.root Elkies28.K28Z002.datum999.root Elkies28.K28Z003.datum000.root
    50415 50416 50417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum998 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum998 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum998 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum999 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum999 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum999 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum000 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum000 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum000 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142067) =
      [(50415, 2), (50416, 2), (50417, 2)])

/-- Fully split scalar CSR row 142068, above 618833. -/
theorem row_142068 : ordinaryPi (FullData.A.row (142068 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 618833) := ⟨Elkies28.K28Z003.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142068 : Fin 149155) 618833
    Elkies28.K28Z003.datum005.translatedRoot Elkies28.K28Z003.datum006.translatedRoot Elkies28.K28Z003.datum007.translatedRoot
    Elkies28.K28Z003.datum005.exponent Elkies28.K28Z003.datum006.exponent Elkies28.K28Z003.datum007.exponent
    Elkies28.K28Z003.datum005.root Elkies28.K28Z003.datum006.root Elkies28.K28Z003.datum007.root
    50422 50423 50424
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum005 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum005 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum005 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum006 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum006 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum006 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum007 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum007 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum007 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50424, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142068) =
      [(50422, 2), (50423, 2), (50424, 2)])

/-- Fully split scalar CSR row 142069, above 618941. -/
theorem row_142069 : ordinaryPi (FullData.A.row (142069 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 618941) := ⟨Elkies28.K28Z003.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142069 : Fin 149155) 618941
    Elkies28.K28Z003.datum014.translatedRoot Elkies28.K28Z003.datum015.translatedRoot Elkies28.K28Z003.datum016.translatedRoot
    Elkies28.K28Z003.datum014.exponent Elkies28.K28Z003.datum015.exponent Elkies28.K28Z003.datum016.exponent
    Elkies28.K28Z003.datum014.root Elkies28.K28Z003.datum015.root Elkies28.K28Z003.datum016.root
    50431 50432 50433
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum014 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum014 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum014 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum015 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum015 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum015 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum016 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum016 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum016 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50433, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142069) =
      [(50431, 2), (50432, 2), (50433, 2)])

/-- Fully split scalar CSR row 142070, above 619139. -/
theorem row_142070 : ordinaryPi (FullData.A.row (142070 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 619139) := ⟨Elkies28.K28Z003.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142070 : Fin 149155) 619139
    Elkies28.K28Z003.datum028.translatedRoot Elkies28.K28Z003.datum029.translatedRoot Elkies28.K28Z003.datum030.translatedRoot
    Elkies28.K28Z003.datum028.exponent Elkies28.K28Z003.datum029.exponent Elkies28.K28Z003.datum030.exponent
    Elkies28.K28Z003.datum028.root Elkies28.K28Z003.datum029.root Elkies28.K28Z003.datum030.root
    50445 50446 50447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum028 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum028 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum028 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum029 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum029 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum029 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum030 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum030 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum030 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142070) =
      [(50445, 2), (50446, 2), (50447, 2)])

/-- Fully split scalar CSR row 142071, above 619187. -/
theorem row_142071 : ordinaryPi (FullData.A.row (142071 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 619187) := ⟨Elkies28.K28Z003.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142071 : Fin 149155) 619187
    Elkies28.K28Z003.datum033.translatedRoot Elkies28.K28Z003.datum034.translatedRoot Elkies28.K28Z003.datum035.translatedRoot
    Elkies28.K28Z003.datum033.exponent Elkies28.K28Z003.datum034.exponent Elkies28.K28Z003.datum035.exponent
    Elkies28.K28Z003.datum033.root Elkies28.K28Z003.datum034.root Elkies28.K28Z003.datum035.root
    50450 50451 50452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum033 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum033 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum033 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum034 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum034 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum034 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum035 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum035 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum035 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142071) =
      [(50450, 2), (50451, 2), (50452, 2)])

/-- Fully split scalar CSR row 142072, above 619207. -/
theorem row_142072 : ordinaryPi (FullData.A.row (142072 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 619207) := ⟨Elkies28.K28Z003.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142072 : Fin 149155) 619207
    Elkies28.K28Z003.datum037.translatedRoot Elkies28.K28Z003.datum038.translatedRoot Elkies28.K28Z003.datum039.translatedRoot
    Elkies28.K28Z003.datum037.exponent Elkies28.K28Z003.datum038.exponent Elkies28.K28Z003.datum039.exponent
    Elkies28.K28Z003.datum037.root Elkies28.K28Z003.datum038.root Elkies28.K28Z003.datum039.root
    50454 50455 50456
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum037 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum037 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum037 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum038 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum038 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum038 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum039 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum039 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum039 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50456, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142072) =
      [(50454, 2), (50455, 2), (50456, 2)])

/-- Fully split scalar CSR row 142073, above 619273. -/
theorem row_142073 : ordinaryPi (FullData.A.row (142073 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 619273) := ⟨Elkies28.K28Z003.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142073 : Fin 149155) 619273
    Elkies28.K28Z003.datum042.translatedRoot Elkies28.K28Z003.datum043.translatedRoot Elkies28.K28Z003.datum044.translatedRoot
    Elkies28.K28Z003.datum042.exponent Elkies28.K28Z003.datum043.exponent Elkies28.K28Z003.datum044.exponent
    Elkies28.K28Z003.datum042.root Elkies28.K28Z003.datum043.root Elkies28.K28Z003.datum044.root
    50459 50460 50461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum042 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum042 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum043 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum043 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum043 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum044 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum044 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum044 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142073) =
      [(50459, 2), (50460, 2), (50461, 2)])

/-- Fully split scalar CSR row 142074, above 619313. -/
theorem row_142074 : ordinaryPi (FullData.A.row (142074 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 619313) := ⟨Elkies28.K28Z003.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142074 : Fin 149155) 619313
    Elkies28.K28Z003.datum048.translatedRoot Elkies28.K28Z003.datum049.translatedRoot Elkies28.K28Z003.datum050.translatedRoot
    Elkies28.K28Z003.datum048.exponent Elkies28.K28Z003.datum049.exponent Elkies28.K28Z003.datum050.exponent
    Elkies28.K28Z003.datum048.root Elkies28.K28Z003.datum049.root Elkies28.K28Z003.datum050.root
    50465 50466 50467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum048 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum048 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum048 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum049 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum049 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum049 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum050 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum050 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum050 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142074) =
      [(50465, 2), (50466, 2), (50467, 2)])

/-- Fully split scalar CSR row 142075, above 619573. -/
theorem row_142075 : ordinaryPi (FullData.A.row (142075 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 619573) := ⟨Elkies28.K28Z003.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142075 : Fin 149155) 619573
    Elkies28.K28Z003.datum058.translatedRoot Elkies28.K28Z003.datum059.translatedRoot Elkies28.K28Z003.datum060.translatedRoot
    Elkies28.K28Z003.datum058.exponent Elkies28.K28Z003.datum059.exponent Elkies28.K28Z003.datum060.exponent
    Elkies28.K28Z003.datum058.root Elkies28.K28Z003.datum059.root Elkies28.K28Z003.datum060.root
    50475 50476 50477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum058 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum058 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum058 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum059 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum059 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum059 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum060 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum060 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum060 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142075) =
      [(50475, 2), (50476, 2), (50477, 2)])

/-- Fully split scalar CSR row 142076, above 619687. -/
theorem row_142076 : ordinaryPi (FullData.A.row (142076 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 619687) := ⟨Elkies28.K28Z003.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142076 : Fin 149155) 619687
    Elkies28.K28Z003.datum066.translatedRoot Elkies28.K28Z003.datum067.translatedRoot Elkies28.K28Z003.datum068.translatedRoot
    Elkies28.K28Z003.datum066.exponent Elkies28.K28Z003.datum067.exponent Elkies28.K28Z003.datum068.exponent
    Elkies28.K28Z003.datum066.root Elkies28.K28Z003.datum067.root Elkies28.K28Z003.datum068.root
    50483 50484 50485
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum066 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum066 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum067 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum067 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum068 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum068 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50485, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142076) =
      [(50483, 2), (50484, 2), (50485, 2)])

/-- Fully split scalar CSR row 142077, above 619693. -/
theorem row_142077 : ordinaryPi (FullData.A.row (142077 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 619693) := ⟨Elkies28.K28Z003.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142077 : Fin 149155) 619693
    Elkies28.K28Z003.datum069.translatedRoot Elkies28.K28Z003.datum070.translatedRoot Elkies28.K28Z003.datum071.translatedRoot
    Elkies28.K28Z003.datum069.exponent Elkies28.K28Z003.datum070.exponent Elkies28.K28Z003.datum071.exponent
    Elkies28.K28Z003.datum069.root Elkies28.K28Z003.datum070.root Elkies28.K28Z003.datum071.root
    50486 50487 50488
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum069 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum069 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum070 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum070 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum070 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum071 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum071 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum071 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50488, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142077) =
      [(50486, 2), (50487, 2), (50488, 2)])

/-- Fully split scalar CSR row 142078, above 619739. -/
theorem row_142078 : ordinaryPi (FullData.A.row (142078 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 619739) := ⟨Elkies28.K28Z003.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142078 : Fin 149155) 619739
    Elkies28.K28Z003.datum072.translatedRoot Elkies28.K28Z003.datum073.translatedRoot Elkies28.K28Z003.datum074.translatedRoot
    Elkies28.K28Z003.datum072.exponent Elkies28.K28Z003.datum073.exponent Elkies28.K28Z003.datum074.exponent
    Elkies28.K28Z003.datum072.root Elkies28.K28Z003.datum073.root Elkies28.K28Z003.datum074.root
    50489 50490 50491
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum072 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum072 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum072 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum073 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum073 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum073 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum074 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum074 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum074 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50491, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142078) =
      [(50489, 2), (50490, 2), (50491, 2)])

/-- Fully split scalar CSR row 142079, above 619813. -/
theorem row_142079 : ordinaryPi (FullData.A.row (142079 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 619813) := ⟨Elkies28.K28Z003.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142079 : Fin 149155) 619813
    Elkies28.K28Z003.datum081.translatedRoot Elkies28.K28Z003.datum082.translatedRoot Elkies28.K28Z003.datum083.translatedRoot
    Elkies28.K28Z003.datum081.exponent Elkies28.K28Z003.datum082.exponent Elkies28.K28Z003.datum083.exponent
    Elkies28.K28Z003.datum081.root Elkies28.K28Z003.datum082.root Elkies28.K28Z003.datum083.root
    50498 50499 50500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum081 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum081 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum081 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum082 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum082 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum082 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum083 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum083 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum083 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142079) =
      [(50498, 2), (50499, 2), (50500, 2)])

/-- Fully split scalar CSR row 142080, above 619819. -/
theorem row_142080 : ordinaryPi (FullData.A.row (142080 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 619819) := ⟨Elkies28.K28Z003.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142080 : Fin 149155) 619819
    Elkies28.K28Z003.datum084.translatedRoot Elkies28.K28Z003.datum085.translatedRoot Elkies28.K28Z003.datum086.translatedRoot
    Elkies28.K28Z003.datum084.exponent Elkies28.K28Z003.datum085.exponent Elkies28.K28Z003.datum086.exponent
    Elkies28.K28Z003.datum084.root Elkies28.K28Z003.datum085.root Elkies28.K28Z003.datum086.root
    50501 50502 50503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum084 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum084 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum084 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum085 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum085 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum086 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum086 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum086 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142080) =
      [(50501, 2), (50502, 2), (50503, 2)])

/-- Fully split scalar CSR row 142081, above 619967. -/
theorem row_142081 : ordinaryPi (FullData.A.row (142081 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 619967) := ⟨Elkies28.K28Z003.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142081 : Fin 149155) 619967
    Elkies28.K28Z003.datum091.translatedRoot Elkies28.K28Z003.datum092.translatedRoot Elkies28.K28Z003.datum093.translatedRoot
    Elkies28.K28Z003.datum091.exponent Elkies28.K28Z003.datum092.exponent Elkies28.K28Z003.datum093.exponent
    Elkies28.K28Z003.datum091.root Elkies28.K28Z003.datum092.root Elkies28.K28Z003.datum093.root
    50508 50509 50510
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum091 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum091 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum092 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum092 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum093 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum093 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum093 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50510, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142081) =
      [(50508, 2), (50509, 2), (50510, 2)])

/-- Fully split scalar CSR row 142082, above 619987. -/
theorem row_142082 : ordinaryPi (FullData.A.row (142082 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 619987) := ⟨Elkies28.K28Z003.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142082 : Fin 149155) 619987
    Elkies28.K28Z003.datum095.translatedRoot Elkies28.K28Z003.datum096.translatedRoot Elkies28.K28Z003.datum097.translatedRoot
    Elkies28.K28Z003.datum095.exponent Elkies28.K28Z003.datum096.exponent Elkies28.K28Z003.datum097.exponent
    Elkies28.K28Z003.datum095.root Elkies28.K28Z003.datum096.root Elkies28.K28Z003.datum097.root
    50512 50513 50514
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum095 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum095 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum095 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum096 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum096 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum096 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum097 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum097 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum097 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50514, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142082) =
      [(50512, 2), (50513, 2), (50514, 2)])

/-- Fully split scalar CSR row 142083, above 620171. -/
theorem row_142083 : ordinaryPi (FullData.A.row (142083 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 620171) := ⟨Elkies28.K28Z003.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142083 : Fin 149155) 620171
    Elkies28.K28Z003.datum102.translatedRoot Elkies28.K28Z003.datum103.translatedRoot Elkies28.K28Z003.datum104.translatedRoot
    Elkies28.K28Z003.datum102.exponent Elkies28.K28Z003.datum103.exponent Elkies28.K28Z003.datum104.exponent
    Elkies28.K28Z003.datum102.root Elkies28.K28Z003.datum103.root Elkies28.K28Z003.datum104.root
    50519 50520 50521
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum102 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum102 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum102 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum103 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum103 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum103 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum104 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum104 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum104 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50521, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142083) =
      [(50519, 2), (50520, 2), (50521, 2)])

/-- Fully split scalar CSR row 142084, above 620317. -/
theorem row_142084 : ordinaryPi (FullData.A.row (142084 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 620317) := ⟨Elkies28.K28Z003.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142084 : Fin 149155) 620317
    Elkies28.K28Z003.datum111.translatedRoot Elkies28.K28Z003.datum112.translatedRoot Elkies28.K28Z003.datum113.translatedRoot
    Elkies28.K28Z003.datum111.exponent Elkies28.K28Z003.datum112.exponent Elkies28.K28Z003.datum113.exponent
    Elkies28.K28Z003.datum111.root Elkies28.K28Z003.datum112.root Elkies28.K28Z003.datum113.root
    50528 50529 50530
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum111 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum111 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum111 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum112 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum112 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum112 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum113 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum113 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum113 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50530, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142084) =
      [(50528, 2), (50529, 2), (50530, 2)])

/-- Fully split scalar CSR row 142085, above 620461. -/
theorem row_142085 : ordinaryPi (FullData.A.row (142085 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 620461) := ⟨Elkies28.K28Z003.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142085 : Fin 149155) 620461
    Elkies28.K28Z003.datum120.translatedRoot Elkies28.K28Z003.datum121.translatedRoot Elkies28.K28Z003.datum122.translatedRoot
    Elkies28.K28Z003.datum120.exponent Elkies28.K28Z003.datum121.exponent Elkies28.K28Z003.datum122.exponent
    Elkies28.K28Z003.datum120.root Elkies28.K28Z003.datum121.root Elkies28.K28Z003.datum122.root
    50537 50538 50539
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum120 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum120 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum121 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum121 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum121 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum122 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum122 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum122 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50539, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142085) =
      [(50537, 2), (50538, 2), (50539, 2)])

/-- Fully split scalar CSR row 142086, above 620639. -/
theorem row_142086 : ordinaryPi (FullData.A.row (142086 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 620639) := ⟨Elkies28.K28Z003.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142086 : Fin 149155) 620639
    Elkies28.K28Z003.datum131.translatedRoot Elkies28.K28Z003.datum132.translatedRoot Elkies28.K28Z003.datum133.translatedRoot
    Elkies28.K28Z003.datum131.exponent Elkies28.K28Z003.datum132.exponent Elkies28.K28Z003.datum133.exponent
    Elkies28.K28Z003.datum131.root Elkies28.K28Z003.datum132.root Elkies28.K28Z003.datum133.root
    50548 50549 50550
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum131 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum131 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum132 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum132 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum133 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum133 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum133 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50550, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142086) =
      [(50548, 2), (50549, 2), (50550, 2)])

/-- Fully split scalar CSR row 142087, above 620689. -/
theorem row_142087 : ordinaryPi (FullData.A.row (142087 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 620689) := ⟨Elkies28.K28Z003.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142087 : Fin 149155) 620689
    Elkies28.K28Z003.datum137.translatedRoot Elkies28.K28Z003.datum138.translatedRoot Elkies28.K28Z003.datum139.translatedRoot
    Elkies28.K28Z003.datum137.exponent Elkies28.K28Z003.datum138.exponent Elkies28.K28Z003.datum139.exponent
    Elkies28.K28Z003.datum137.root Elkies28.K28Z003.datum138.root Elkies28.K28Z003.datum139.root
    50554 50555 50556
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum137 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum137 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum137 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum138 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum138 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum138 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum139 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum139 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum139 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50556, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142087) =
      [(50554, 2), (50555, 2), (50556, 2)])

/-- Fully split scalar CSR row 142088, above 620771. -/
theorem row_142088 : ordinaryPi (FullData.A.row (142088 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 620771) := ⟨Elkies28.K28Z003.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142088 : Fin 149155) 620771
    Elkies28.K28Z003.datum143.translatedRoot Elkies28.K28Z003.datum144.translatedRoot Elkies28.K28Z003.datum145.translatedRoot
    Elkies28.K28Z003.datum143.exponent Elkies28.K28Z003.datum144.exponent Elkies28.K28Z003.datum145.exponent
    Elkies28.K28Z003.datum143.root Elkies28.K28Z003.datum144.root Elkies28.K28Z003.datum145.root
    50560 50561 50562
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum143 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum143 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum143 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum144 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum144 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum144 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum145 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum145 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum145 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50562, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142088) =
      [(50560, 2), (50561, 2), (50562, 2)])

/-- Fully split scalar CSR row 142089, above 621083. -/
theorem row_142089 : ordinaryPi (FullData.A.row (142089 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 621083) := ⟨Elkies28.K28Z003.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142089 : Fin 149155) 621083
    Elkies28.K28Z003.datum158.translatedRoot Elkies28.K28Z003.datum159.translatedRoot Elkies28.K28Z003.datum160.translatedRoot
    Elkies28.K28Z003.datum158.exponent Elkies28.K28Z003.datum159.exponent Elkies28.K28Z003.datum160.exponent
    Elkies28.K28Z003.datum158.root Elkies28.K28Z003.datum159.root Elkies28.K28Z003.datum160.root
    50575 50576 50577
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum158 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum158 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum158 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum159 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum159 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum159 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum160 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum160 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50577, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142089) =
      [(50575, 2), (50576, 2), (50577, 2)])

/-- Fully split scalar CSR row 142090, above 621227. -/
theorem row_142090 : ordinaryPi (FullData.A.row (142090 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 621227) := ⟨Elkies28.K28Z003.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142090 : Fin 149155) 621227
    Elkies28.K28Z003.datum165.translatedRoot Elkies28.K28Z003.datum166.translatedRoot Elkies28.K28Z003.datum167.translatedRoot
    Elkies28.K28Z003.datum165.exponent Elkies28.K28Z003.datum166.exponent Elkies28.K28Z003.datum167.exponent
    Elkies28.K28Z003.datum165.root Elkies28.K28Z003.datum166.root Elkies28.K28Z003.datum167.root
    50582 50583 50584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum165 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum165 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum165 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum166 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum166 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum166 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum167 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum167 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum167 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142090) =
      [(50582, 2), (50583, 2), (50584, 2)])

/-- Fully split scalar CSR row 142091, above 621239. -/
theorem row_142091 : ordinaryPi (FullData.A.row (142091 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 621239) := ⟨Elkies28.K28Z003.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142091 : Fin 149155) 621239
    Elkies28.K28Z003.datum168.translatedRoot Elkies28.K28Z003.datum169.translatedRoot Elkies28.K28Z003.datum170.translatedRoot
    Elkies28.K28Z003.datum168.exponent Elkies28.K28Z003.datum169.exponent Elkies28.K28Z003.datum170.exponent
    Elkies28.K28Z003.datum168.root Elkies28.K28Z003.datum169.root Elkies28.K28Z003.datum170.root
    50585 50586 50587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum168 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum168 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum168 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum169 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum169 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum169 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum170 ∈ Elkies28.K28C252.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum170 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum170 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142091) =
      [(50585, 2), (50586, 2), (50587, 2)])

/-- Fully split scalar CSR row 142092, above 621611. -/
theorem row_142092 : ordinaryPi (FullData.A.row (142092 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 621611) := ⟨Elkies28.K28Z003.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142092 : Fin 149155) 621611
    Elkies28.K28Z003.datum187.translatedRoot Elkies28.K28Z003.datum188.translatedRoot Elkies28.K28Z003.datum189.translatedRoot
    Elkies28.K28Z003.datum187.exponent Elkies28.K28Z003.datum188.exponent Elkies28.K28Z003.datum189.exponent
    Elkies28.K28Z003.datum187.root Elkies28.K28Z003.datum188.root Elkies28.K28Z003.datum189.root
    50604 50605 50606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum187 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum187 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum187 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum188 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum188 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum188 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum189 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum189 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum189 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142092) =
      [(50604, 2), (50605, 2), (50606, 2)])

/-- Fully split scalar CSR row 142093, above 621617. -/
theorem row_142093 : ordinaryPi (FullData.A.row (142093 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 621617) := ⟨Elkies28.K28Z003.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142093 : Fin 149155) 621617
    Elkies28.K28Z003.datum190.translatedRoot Elkies28.K28Z003.datum191.translatedRoot Elkies28.K28Z003.datum192.translatedRoot
    Elkies28.K28Z003.datum190.exponent Elkies28.K28Z003.datum191.exponent Elkies28.K28Z003.datum192.exponent
    Elkies28.K28Z003.datum190.root Elkies28.K28Z003.datum191.root Elkies28.K28Z003.datum192.root
    50607 50608 50609
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum190 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum190 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum191 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum191 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum191 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum192 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum192 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum192 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50609, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142093) =
      [(50607, 2), (50608, 2), (50609, 2)])

/-- Fully split scalar CSR row 142094, above 621641. -/
theorem row_142094 : ordinaryPi (FullData.A.row (142094 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 621641) := ⟨Elkies28.K28Z003.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142094 : Fin 149155) 621641
    Elkies28.K28Z003.datum195.translatedRoot Elkies28.K28Z003.datum196.translatedRoot Elkies28.K28Z003.datum197.translatedRoot
    Elkies28.K28Z003.datum195.exponent Elkies28.K28Z003.datum196.exponent Elkies28.K28Z003.datum197.exponent
    Elkies28.K28Z003.datum195.root Elkies28.K28Z003.datum196.root Elkies28.K28Z003.datum197.root
    50612 50613 50614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum195 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum195 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum196 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum196 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum197 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum197 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum197 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142094) =
      [(50612, 2), (50613, 2), (50614, 2)])

/-- Fully split scalar CSR row 142095, above 621923. -/
theorem row_142095 : ordinaryPi (FullData.A.row (142095 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 621923) := ⟨Elkies28.K28Z003.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142095 : Fin 149155) 621923
    Elkies28.K28Z003.datum210.translatedRoot Elkies28.K28Z003.datum211.translatedRoot Elkies28.K28Z003.datum212.translatedRoot
    Elkies28.K28Z003.datum210.exponent Elkies28.K28Z003.datum211.exponent Elkies28.K28Z003.datum212.exponent
    Elkies28.K28Z003.datum210.root Elkies28.K28Z003.datum211.root Elkies28.K28Z003.datum212.root
    50627 50628 50629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum210 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum210 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum210 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum211 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum211 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum211 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum212 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum212 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum212 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142095) =
      [(50627, 2), (50628, 2), (50629, 2)])

/-- Fully split scalar CSR row 142096, above 621983. -/
theorem row_142096 : ordinaryPi (FullData.A.row (142096 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 621983) := ⟨Elkies28.K28Z003.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142096 : Fin 149155) 621983
    Elkies28.K28Z003.datum214.translatedRoot Elkies28.K28Z003.datum215.translatedRoot Elkies28.K28Z003.datum216.translatedRoot
    Elkies28.K28Z003.datum214.exponent Elkies28.K28Z003.datum215.exponent Elkies28.K28Z003.datum216.exponent
    Elkies28.K28Z003.datum214.root Elkies28.K28Z003.datum215.root Elkies28.K28Z003.datum216.root
    50631 50632 50633
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum214 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum214 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum214 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum215 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum215 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum216 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum216 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum216 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50633, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142096) =
      [(50631, 2), (50632, 2), (50633, 2)])

/-- Fully split scalar CSR row 142097, above 622051. -/
theorem row_142097 : ordinaryPi (FullData.A.row (142097 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 622051) := ⟨Elkies28.K28Z003.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142097 : Fin 149155) 622051
    Elkies28.K28Z003.datum220.translatedRoot Elkies28.K28Z003.datum221.translatedRoot Elkies28.K28Z003.datum222.translatedRoot
    Elkies28.K28Z003.datum220.exponent Elkies28.K28Z003.datum221.exponent Elkies28.K28Z003.datum222.exponent
    Elkies28.K28Z003.datum220.root Elkies28.K28Z003.datum221.root Elkies28.K28Z003.datum222.root
    50637 50638 50639
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum220 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum220 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum220 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum221 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum221 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum221 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum222 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum222 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum222 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50639, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142097) =
      [(50637, 2), (50638, 2), (50639, 2)])

/-- Fully split scalar CSR row 142098, above 622091. -/
theorem row_142098 : ordinaryPi (FullData.A.row (142098 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 622091) := ⟨Elkies28.K28Z003.datum225.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142098 : Fin 149155) 622091
    Elkies28.K28Z003.datum225.translatedRoot Elkies28.K28Z003.datum226.translatedRoot Elkies28.K28Z003.datum227.translatedRoot
    Elkies28.K28Z003.datum225.exponent Elkies28.K28Z003.datum226.exponent Elkies28.K28Z003.datum227.exponent
    Elkies28.K28Z003.datum225.root Elkies28.K28Z003.datum226.root Elkies28.K28Z003.datum227.root
    50642 50643 50644
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum225 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum225 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum226 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum226 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum227 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum227 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum227 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50644, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142098) =
      [(50642, 2), (50643, 2), (50644, 2)])

/-- Fully split scalar CSR row 142099, above 622103. -/
theorem row_142099 : ordinaryPi (FullData.A.row (142099 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 622103) := ⟨Elkies28.K28Z003.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142099 : Fin 149155) 622103
    Elkies28.K28Z003.datum228.translatedRoot Elkies28.K28Z003.datum229.translatedRoot Elkies28.K28Z003.datum230.translatedRoot
    Elkies28.K28Z003.datum228.exponent Elkies28.K28Z003.datum229.exponent Elkies28.K28Z003.datum230.exponent
    Elkies28.K28Z003.datum228.root Elkies28.K28Z003.datum229.root Elkies28.K28Z003.datum230.root
    50645 50646 50647
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum228 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum228 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum229 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum229 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum229 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum230 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum230 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum230 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50647, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142099) =
      [(50645, 2), (50646, 2), (50647, 2)])

/-- Fully split scalar CSR row 142100, above 622133. -/
theorem row_142100 : ordinaryPi (FullData.A.row (142100 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 622133) := ⟨Elkies28.K28Z003.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142100 : Fin 149155) 622133
    Elkies28.K28Z003.datum233.translatedRoot Elkies28.K28Z003.datum234.translatedRoot Elkies28.K28Z003.datum235.translatedRoot
    Elkies28.K28Z003.datum233.exponent Elkies28.K28Z003.datum234.exponent Elkies28.K28Z003.datum235.exponent
    Elkies28.K28Z003.datum233.root Elkies28.K28Z003.datum234.root Elkies28.K28Z003.datum235.root
    50650 50651 50652
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum233 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum233 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum233 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum234 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum234 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum234 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum235 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum235 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum235 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50652, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142100) =
      [(50650, 2), (50651, 2), (50652, 2)])

/-- Fully split scalar CSR row 142101, above 622313. -/
theorem row_142101 : ordinaryPi (FullData.A.row (142101 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 622313) := ⟨Elkies28.K28Z003.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142101 : Fin 149155) 622313
    Elkies28.K28Z003.datum240.translatedRoot Elkies28.K28Z003.datum241.translatedRoot Elkies28.K28Z003.datum242.translatedRoot
    Elkies28.K28Z003.datum240.exponent Elkies28.K28Z003.datum241.exponent Elkies28.K28Z003.datum242.exponent
    Elkies28.K28Z003.datum240.root Elkies28.K28Z003.datum241.root Elkies28.K28Z003.datum242.root
    50657 50658 50659
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum240 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum240 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum240 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum241 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum241 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum241 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum242 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum242 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum242 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50659, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142101) =
      [(50657, 2), (50658, 2), (50659, 2)])

/-- Fully split scalar CSR row 142102, above 622367. -/
theorem row_142102 : ordinaryPi (FullData.A.row (142102 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 622367) := ⟨Elkies28.K28Z003.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142102 : Fin 149155) 622367
    Elkies28.K28Z003.datum246.translatedRoot Elkies28.K28Z003.datum247.translatedRoot Elkies28.K28Z003.datum248.translatedRoot
    Elkies28.K28Z003.datum246.exponent Elkies28.K28Z003.datum247.exponent Elkies28.K28Z003.datum248.exponent
    Elkies28.K28Z003.datum246.root Elkies28.K28Z003.datum247.root Elkies28.K28Z003.datum248.root
    50663 50664 50665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum246 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum246 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum246 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum247 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum247 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum248 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum248 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum248 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142102) =
      [(50663, 2), (50664, 2), (50665, 2)])

/-- Fully split scalar CSR row 142103, above 622397. -/
theorem row_142103 : ordinaryPi (FullData.A.row (142103 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 622397) := ⟨Elkies28.K28Z003.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142103 : Fin 149155) 622397
    Elkies28.K28Z003.datum249.translatedRoot Elkies28.K28Z003.datum250.translatedRoot Elkies28.K28Z003.datum251.translatedRoot
    Elkies28.K28Z003.datum249.exponent Elkies28.K28Z003.datum250.exponent Elkies28.K28Z003.datum251.exponent
    Elkies28.K28Z003.datum249.root Elkies28.K28Z003.datum250.root Elkies28.K28Z003.datum251.root
    50666 50667 50668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum249 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum249 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum250 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum250 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum250 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum251 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum251 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum251 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142103) =
      [(50666, 2), (50667, 2), (50668, 2)])

/-- Fully split scalar CSR row 142104, above 622481. -/
theorem row_142104 : ordinaryPi (FullData.A.row (142104 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 622481) := ⟨Elkies28.K28Z003.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142104 : Fin 149155) 622481
    Elkies28.K28Z003.datum253.translatedRoot Elkies28.K28Z003.datum254.translatedRoot Elkies28.K28Z003.datum255.translatedRoot
    Elkies28.K28Z003.datum253.exponent Elkies28.K28Z003.datum254.exponent Elkies28.K28Z003.datum255.exponent
    Elkies28.K28Z003.datum253.root Elkies28.K28Z003.datum254.root Elkies28.K28Z003.datum255.root
    50670 50671 50672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum253 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum253 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum253 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum254 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum254 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum255 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum255 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142104) =
      [(50670, 2), (50671, 2), (50672, 2)])

/-- Fully split scalar CSR row 142105, above 622547. -/
theorem row_142105 : ordinaryPi (FullData.A.row (142105 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 622547) := ⟨Elkies28.K28Z003.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142105 : Fin 149155) 622547
    Elkies28.K28Z003.datum261.translatedRoot Elkies28.K28Z003.datum262.translatedRoot Elkies28.K28Z003.datum263.translatedRoot
    Elkies28.K28Z003.datum261.exponent Elkies28.K28Z003.datum262.exponent Elkies28.K28Z003.datum263.exponent
    Elkies28.K28Z003.datum261.root Elkies28.K28Z003.datum262.root Elkies28.K28Z003.datum263.root
    50678 50679 50680
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum261 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum261 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum261 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum262 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum262 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum262 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum263 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum263 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum263 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50680, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142105) =
      [(50678, 2), (50679, 2), (50680, 2)])

/-- Fully split scalar CSR row 142106, above 622607. -/
theorem row_142106 : ordinaryPi (FullData.A.row (142106 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 622607) := ⟨Elkies28.K28Z003.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142106 : Fin 149155) 622607
    Elkies28.K28Z003.datum267.translatedRoot Elkies28.K28Z003.datum268.translatedRoot Elkies28.K28Z003.datum269.translatedRoot
    Elkies28.K28Z003.datum267.exponent Elkies28.K28Z003.datum268.exponent Elkies28.K28Z003.datum269.exponent
    Elkies28.K28Z003.datum267.root Elkies28.K28Z003.datum268.root Elkies28.K28Z003.datum269.root
    50684 50685 50686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum267 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum267 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum267 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum268 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum268 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum268 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum269 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum269 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum269 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142106) =
      [(50684, 2), (50685, 2), (50686, 2)])

/-- Fully split scalar CSR row 142107, above 622669. -/
theorem row_142107 : ordinaryPi (FullData.A.row (142107 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 622669) := ⟨Elkies28.K28Z003.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142107 : Fin 149155) 622669
    Elkies28.K28Z003.datum274.translatedRoot Elkies28.K28Z003.datum275.translatedRoot Elkies28.K28Z003.datum276.translatedRoot
    Elkies28.K28Z003.datum274.exponent Elkies28.K28Z003.datum275.exponent Elkies28.K28Z003.datum276.exponent
    Elkies28.K28Z003.datum274.root Elkies28.K28Z003.datum275.root Elkies28.K28Z003.datum276.root
    50691 50692 50693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum274 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum274 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum275 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum275 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum276 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum276 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142107) =
      [(50691, 2), (50692, 2), (50693, 2)])

/-- Fully split scalar CSR row 142108, above 622751. -/
theorem row_142108 : ordinaryPi (FullData.A.row (142108 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 622751) := ⟨Elkies28.K28Z003.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142108 : Fin 149155) 622751
    Elkies28.K28Z003.datum278.translatedRoot Elkies28.K28Z003.datum279.translatedRoot Elkies28.K28Z003.datum280.translatedRoot
    Elkies28.K28Z003.datum278.exponent Elkies28.K28Z003.datum279.exponent Elkies28.K28Z003.datum280.exponent
    Elkies28.K28Z003.datum278.root Elkies28.K28Z003.datum279.root Elkies28.K28Z003.datum280.root
    50695 50696 50697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum278 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum278 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum278 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum279 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum279 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum279 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum280 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum280 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum280 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142108) =
      [(50695, 2), (50696, 2), (50697, 2)])

/-- Fully split scalar CSR row 142109, above 622861. -/
theorem row_142109 : ordinaryPi (FullData.A.row (142109 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 622861) := ⟨Elkies28.K28Z003.datum285.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142109 : Fin 149155) 622861
    Elkies28.K28Z003.datum285.translatedRoot Elkies28.K28Z003.datum286.translatedRoot Elkies28.K28Z003.datum287.translatedRoot
    Elkies28.K28Z003.datum285.exponent Elkies28.K28Z003.datum286.exponent Elkies28.K28Z003.datum287.exponent
    Elkies28.K28Z003.datum285.root Elkies28.K28Z003.datum286.root Elkies28.K28Z003.datum287.root
    50702 50703 50704
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum285 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum285 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum285 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum286 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum286 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum286 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum287 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum287 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50704, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142109) =
      [(50702, 2), (50703, 2), (50704, 2)])

/-- Fully split scalar CSR row 142110, above 623041. -/
theorem row_142110 : ordinaryPi (FullData.A.row (142110 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623041) := ⟨Elkies28.K28Z003.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142110 : Fin 149155) 623041
    Elkies28.K28Z003.datum293.translatedRoot Elkies28.K28Z003.datum294.translatedRoot Elkies28.K28Z003.datum295.translatedRoot
    Elkies28.K28Z003.datum293.exponent Elkies28.K28Z003.datum294.exponent Elkies28.K28Z003.datum295.exponent
    Elkies28.K28Z003.datum293.root Elkies28.K28Z003.datum294.root Elkies28.K28Z003.datum295.root
    50710 50711 50712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum293 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum293 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum294 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum294 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum294 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum295 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum295 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum295 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142110) =
      [(50710, 2), (50711, 2), (50712, 2)])

/-- Fully split scalar CSR row 142111, above 623261. -/
theorem row_142111 : ordinaryPi (FullData.A.row (142111 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623261) := ⟨Elkies28.K28Z003.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142111 : Fin 149155) 623261
    Elkies28.K28Z003.datum299.translatedRoot Elkies28.K28Z003.datum300.translatedRoot Elkies28.K28Z003.datum301.translatedRoot
    Elkies28.K28Z003.datum299.exponent Elkies28.K28Z003.datum300.exponent Elkies28.K28Z003.datum301.exponent
    Elkies28.K28Z003.datum299.root Elkies28.K28Z003.datum300.root Elkies28.K28Z003.datum301.root
    50716 50717 50718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum299 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum299 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum299 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum300 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum300 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum300 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum301 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum301 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum301 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142111) =
      [(50716, 2), (50717, 2), (50718, 2)])

/-- Fully split scalar CSR row 142112, above 623269. -/
theorem row_142112 : ordinaryPi (FullData.A.row (142112 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623269) := ⟨Elkies28.K28Z003.datum302.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142112 : Fin 149155) 623269
    Elkies28.K28Z003.datum302.translatedRoot Elkies28.K28Z003.datum303.translatedRoot Elkies28.K28Z003.datum304.translatedRoot
    Elkies28.K28Z003.datum302.exponent Elkies28.K28Z003.datum303.exponent Elkies28.K28Z003.datum304.exponent
    Elkies28.K28Z003.datum302.root Elkies28.K28Z003.datum303.root Elkies28.K28Z003.datum304.root
    50719 50720 50721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum302 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum302 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum302 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum303 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum303 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum303 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum304 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum304 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142112) =
      [(50719, 2), (50720, 2), (50721, 2)])

/-- Fully split scalar CSR row 142113, above 623281. -/
theorem row_142113 : ordinaryPi (FullData.A.row (142113 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623281) := ⟨Elkies28.K28Z003.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142113 : Fin 149155) 623281
    Elkies28.K28Z003.datum305.translatedRoot Elkies28.K28Z003.datum306.translatedRoot Elkies28.K28Z003.datum307.translatedRoot
    Elkies28.K28Z003.datum305.exponent Elkies28.K28Z003.datum306.exponent Elkies28.K28Z003.datum307.exponent
    Elkies28.K28Z003.datum305.root Elkies28.K28Z003.datum306.root Elkies28.K28Z003.datum307.root
    50722 50723 50724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum305 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum305 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum306 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum306 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum306 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum307 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum307 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142113) =
      [(50722, 2), (50723, 2), (50724, 2)])

/-- Fully split scalar CSR row 142114, above 623351. -/
theorem row_142114 : ordinaryPi (FullData.A.row (142114 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623351) := ⟨Elkies28.K28Z003.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142114 : Fin 149155) 623351
    Elkies28.K28Z003.datum313.translatedRoot Elkies28.K28Z003.datum314.translatedRoot Elkies28.K28Z003.datum315.translatedRoot
    Elkies28.K28Z003.datum313.exponent Elkies28.K28Z003.datum314.exponent Elkies28.K28Z003.datum315.exponent
    Elkies28.K28Z003.datum313.root Elkies28.K28Z003.datum314.root Elkies28.K28Z003.datum315.root
    50730 50731 50732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum313 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum313 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum313 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum314 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum314 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum314 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum315 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum315 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum315 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142114) =
      [(50730, 2), (50731, 2), (50732, 2)])

/-- Fully split scalar CSR row 142115, above 623353. -/
theorem row_142115 : ordinaryPi (FullData.A.row (142115 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623353) := ⟨Elkies28.K28Z003.datum316.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142115 : Fin 149155) 623353
    Elkies28.K28Z003.datum316.translatedRoot Elkies28.K28Z003.datum317.translatedRoot Elkies28.K28Z003.datum318.translatedRoot
    Elkies28.K28Z003.datum316.exponent Elkies28.K28Z003.datum317.exponent Elkies28.K28Z003.datum318.exponent
    Elkies28.K28Z003.datum316.root Elkies28.K28Z003.datum317.root Elkies28.K28Z003.datum318.root
    50733 50734 50735
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum316 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum316 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum316 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum317 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum317 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum317 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum318 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum318 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50735, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142115) =
      [(50733, 2), (50734, 2), (50735, 2)])

/-- Fully split scalar CSR row 142116, above 623393. -/
theorem row_142116 : ordinaryPi (FullData.A.row (142116 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623393) := ⟨Elkies28.K28Z003.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142116 : Fin 149155) 623393
    Elkies28.K28Z003.datum320.translatedRoot Elkies28.K28Z003.datum321.translatedRoot Elkies28.K28Z003.datum322.translatedRoot
    Elkies28.K28Z003.datum320.exponent Elkies28.K28Z003.datum321.exponent Elkies28.K28Z003.datum322.exponent
    Elkies28.K28Z003.datum320.root Elkies28.K28Z003.datum321.root Elkies28.K28Z003.datum322.root
    50737 50738 50739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum320 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum320 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum321 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum321 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum321 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum322 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum322 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum322 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142116) =
      [(50737, 2), (50738, 2), (50739, 2)])

/-- Fully split scalar CSR row 142117, above 623521. -/
theorem row_142117 : ordinaryPi (FullData.A.row (142117 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623521) := ⟨Elkies28.K28Z003.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142117 : Fin 149155) 623521
    Elkies28.K28Z003.datum327.translatedRoot Elkies28.K28Z003.datum328.translatedRoot Elkies28.K28Z003.datum329.translatedRoot
    Elkies28.K28Z003.datum327.exponent Elkies28.K28Z003.datum328.exponent Elkies28.K28Z003.datum329.exponent
    Elkies28.K28Z003.datum327.root Elkies28.K28Z003.datum328.root Elkies28.K28Z003.datum329.root
    50744 50745 50746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum327 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum327 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum327 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum328 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum328 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum328 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum329 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum329 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum329 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142117) =
      [(50744, 2), (50745, 2), (50746, 2)])

/-- Fully split scalar CSR row 142118, above 623537. -/
theorem row_142118 : ordinaryPi (FullData.A.row (142118 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623537) := ⟨Elkies28.K28Z003.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142118 : Fin 149155) 623537
    Elkies28.K28Z003.datum330.translatedRoot Elkies28.K28Z003.datum331.translatedRoot Elkies28.K28Z003.datum332.translatedRoot
    Elkies28.K28Z003.datum330.exponent Elkies28.K28Z003.datum331.exponent Elkies28.K28Z003.datum332.exponent
    Elkies28.K28Z003.datum330.root Elkies28.K28Z003.datum331.root Elkies28.K28Z003.datum332.root
    50747 50748 50749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum330 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum330 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum331 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum331 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum332 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum332 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142118) =
      [(50747, 2), (50748, 2), (50749, 2)])

/-- Fully split scalar CSR row 142119, above 623591. -/
theorem row_142119 : ordinaryPi (FullData.A.row (142119 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623591) := ⟨Elkies28.K28Z003.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142119 : Fin 149155) 623591
    Elkies28.K28Z003.datum334.translatedRoot Elkies28.K28Z003.datum335.translatedRoot Elkies28.K28Z003.datum336.translatedRoot
    Elkies28.K28Z003.datum334.exponent Elkies28.K28Z003.datum335.exponent Elkies28.K28Z003.datum336.exponent
    Elkies28.K28Z003.datum334.root Elkies28.K28Z003.datum335.root Elkies28.K28Z003.datum336.root
    50751 50752 50753
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum334 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum334 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum334 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum335 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum335 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum335 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum336 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum336 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum336 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50753, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142119) =
      [(50751, 2), (50752, 2), (50753, 2)])

/-- Fully split scalar CSR row 142120, above 623617. -/
theorem row_142120 : ordinaryPi (FullData.A.row (142120 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623617) := ⟨Elkies28.K28Z003.datum337.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142120 : Fin 149155) 623617
    Elkies28.K28Z003.datum337.translatedRoot Elkies28.K28Z003.datum338.translatedRoot Elkies28.K28Z003.datum339.translatedRoot
    Elkies28.K28Z003.datum337.exponent Elkies28.K28Z003.datum338.exponent Elkies28.K28Z003.datum339.exponent
    Elkies28.K28Z003.datum337.root Elkies28.K28Z003.datum338.root Elkies28.K28Z003.datum339.root
    50754 50755 50756
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum337 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum337 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum337 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum338 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum338 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum338 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum339 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum339 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum339 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50756, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142120) =
      [(50754, 2), (50755, 2), (50756, 2)])

/-- Fully split scalar CSR row 142121, above 623677. -/
theorem row_142121 : ordinaryPi (FullData.A.row (142121 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623677) := ⟨Elkies28.K28Z003.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142121 : Fin 149155) 623677
    Elkies28.K28Z003.datum343.translatedRoot Elkies28.K28Z003.datum344.translatedRoot Elkies28.K28Z003.datum345.translatedRoot
    Elkies28.K28Z003.datum343.exponent Elkies28.K28Z003.datum344.exponent Elkies28.K28Z003.datum345.exponent
    Elkies28.K28Z003.datum343.root Elkies28.K28Z003.datum344.root Elkies28.K28Z003.datum345.root
    50760 50761 50762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum343 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum343 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum343 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum344 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum344 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum344 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum345 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum345 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum345 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142121) =
      [(50760, 2), (50761, 2), (50762, 2)])

/-- Fully split scalar CSR row 142122, above 623839. -/
theorem row_142122 : ordinaryPi (FullData.A.row (142122 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623839) := ⟨Elkies28.K28Z003.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142122 : Fin 149155) 623839
    Elkies28.K28Z003.datum353.translatedRoot Elkies28.K28Z003.datum354.translatedRoot Elkies28.K28Z003.datum355.translatedRoot
    Elkies28.K28Z003.datum353.exponent Elkies28.K28Z003.datum354.exponent Elkies28.K28Z003.datum355.exponent
    Elkies28.K28Z003.datum353.root Elkies28.K28Z003.datum354.root Elkies28.K28Z003.datum355.root
    50770 50771 50772
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum353 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum353 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum354 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum354 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum355 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum355 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum355 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50772, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142122) =
      [(50770, 2), (50771, 2), (50772, 2)])

/-- Fully split scalar CSR row 142123, above 623957. -/
theorem row_142123 : ordinaryPi (FullData.A.row (142123 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623957) := ⟨Elkies28.K28Z003.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142123 : Fin 149155) 623957
    Elkies28.K28Z003.datum362.translatedRoot Elkies28.K28Z003.datum363.translatedRoot Elkies28.K28Z003.datum364.translatedRoot
    Elkies28.K28Z003.datum362.exponent Elkies28.K28Z003.datum363.exponent Elkies28.K28Z003.datum364.exponent
    Elkies28.K28Z003.datum362.root Elkies28.K28Z003.datum363.root Elkies28.K28Z003.datum364.root
    50779 50780 50781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum362 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum362 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum362 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum363 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum363 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum364 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum364 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142123) =
      [(50779, 2), (50780, 2), (50781, 2)])

/-- Fully split scalar CSR row 142124, above 623977. -/
theorem row_142124 : ordinaryPi (FullData.A.row (142124 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623977) := ⟨Elkies28.K28Z003.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142124 : Fin 149155) 623977
    Elkies28.K28Z003.datum366.translatedRoot Elkies28.K28Z003.datum367.translatedRoot Elkies28.K28Z003.datum368.translatedRoot
    Elkies28.K28Z003.datum366.exponent Elkies28.K28Z003.datum367.exponent Elkies28.K28Z003.datum368.exponent
    Elkies28.K28Z003.datum366.root Elkies28.K28Z003.datum367.root Elkies28.K28Z003.datum368.root
    50783 50784 50785
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum366 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum366 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum366 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum367 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum367 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum367 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum368 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum368 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum368 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50785, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142124) =
      [(50783, 2), (50784, 2), (50785, 2)])

/-- Fully split scalar CSR row 142125, above 623989. -/
theorem row_142125 : ordinaryPi (FullData.A.row (142125 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 623989) := ⟨Elkies28.K28Z003.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142125 : Fin 149155) 623989
    Elkies28.K28Z003.datum370.translatedRoot Elkies28.K28Z003.datum371.translatedRoot Elkies28.K28Z003.datum372.translatedRoot
    Elkies28.K28Z003.datum370.exponent Elkies28.K28Z003.datum371.exponent Elkies28.K28Z003.datum372.exponent
    Elkies28.K28Z003.datum370.root Elkies28.K28Z003.datum371.root Elkies28.K28Z003.datum372.root
    50787 50788 50789
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum370 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum370 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum371 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum371 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum371 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum372 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum372 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum372 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50789, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142125) =
      [(50787, 2), (50788, 2), (50789, 2)])

/-- Fully split scalar CSR row 142126, above 624037. -/
theorem row_142126 : ordinaryPi (FullData.A.row (142126 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 624037) := ⟨Elkies28.K28Z003.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142126 : Fin 149155) 624037
    Elkies28.K28Z003.datum375.translatedRoot Elkies28.K28Z003.datum376.translatedRoot Elkies28.K28Z003.datum377.translatedRoot
    Elkies28.K28Z003.datum375.exponent Elkies28.K28Z003.datum376.exponent Elkies28.K28Z003.datum377.exponent
    Elkies28.K28Z003.datum375.root Elkies28.K28Z003.datum376.root Elkies28.K28Z003.datum377.root
    50792 50793 50794
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum375 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum375 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum375 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum376 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum376 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum376 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum377 ∈ Elkies28.K28C253.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum377 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum377 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50794, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142126) =
      [(50792, 2), (50793, 2), (50794, 2)])

/-- Fully split scalar CSR row 142127, above 624139. -/
theorem row_142127 : ordinaryPi (FullData.A.row (142127 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 624139) := ⟨Elkies28.K28Z003.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142127 : Fin 149155) 624139
    Elkies28.K28Z003.datum383.translatedRoot Elkies28.K28Z003.datum384.translatedRoot Elkies28.K28Z003.datum385.translatedRoot
    Elkies28.K28Z003.datum383.exponent Elkies28.K28Z003.datum384.exponent Elkies28.K28Z003.datum385.exponent
    Elkies28.K28Z003.datum383.root Elkies28.K28Z003.datum384.root Elkies28.K28Z003.datum385.root
    50800 50801 50802
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum383 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum383 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum383 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum384 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum384 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum385 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum385 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum385 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50802, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142127) =
      [(50800, 2), (50801, 2), (50802, 2)])

/-- Fully split scalar CSR row 142128, above 624149. -/
theorem row_142128 : ordinaryPi (FullData.A.row (142128 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 624149) := ⟨Elkies28.K28Z003.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142128 : Fin 149155) 624149
    Elkies28.K28Z003.datum386.translatedRoot Elkies28.K28Z003.datum387.translatedRoot Elkies28.K28Z003.datum388.translatedRoot
    Elkies28.K28Z003.datum386.exponent Elkies28.K28Z003.datum387.exponent Elkies28.K28Z003.datum388.exponent
    Elkies28.K28Z003.datum386.root Elkies28.K28Z003.datum387.root Elkies28.K28Z003.datum388.root
    50803 50804 50805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum386 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum386 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum386 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum387 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum387 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum387 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum388 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum388 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum388 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142128) =
      [(50803, 2), (50804, 2), (50805, 2)])

/-- Fully split scalar CSR row 142129, above 624391. -/
theorem row_142129 : ordinaryPi (FullData.A.row (142129 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 624391) := ⟨Elkies28.K28Z003.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142129 : Fin 149155) 624391
    Elkies28.K28Z003.datum399.translatedRoot Elkies28.K28Z003.datum400.translatedRoot Elkies28.K28Z003.datum401.translatedRoot
    Elkies28.K28Z003.datum399.exponent Elkies28.K28Z003.datum400.exponent Elkies28.K28Z003.datum401.exponent
    Elkies28.K28Z003.datum399.root Elkies28.K28Z003.datum400.root Elkies28.K28Z003.datum401.root
    50816 50817 50818
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum399 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum399 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum399 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum400 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum400 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum400 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum401 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum401 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum401 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50818, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142129) =
      [(50816, 2), (50817, 2), (50818, 2)])

/-- Fully split scalar CSR row 142130, above 624469. -/
theorem row_142130 : ordinaryPi (FullData.A.row (142130 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 624469) := ⟨Elkies28.K28Z003.datum406.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142130 : Fin 149155) 624469
    Elkies28.K28Z003.datum406.translatedRoot Elkies28.K28Z003.datum407.translatedRoot Elkies28.K28Z003.datum408.translatedRoot
    Elkies28.K28Z003.datum406.exponent Elkies28.K28Z003.datum407.exponent Elkies28.K28Z003.datum408.exponent
    Elkies28.K28Z003.datum406.root Elkies28.K28Z003.datum407.root Elkies28.K28Z003.datum408.root
    50823 50824 50825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum406 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum406 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum406 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum407 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum407 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum407 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum408 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum408 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum408 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142130) =
      [(50823, 2), (50824, 2), (50825, 2)])

/-- Fully split scalar CSR row 142131, above 624497. -/
theorem row_142131 : ordinaryPi (FullData.A.row (142131 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 624497) := ⟨Elkies28.K28Z003.datum410.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142131 : Fin 149155) 624497
    Elkies28.K28Z003.datum410.translatedRoot Elkies28.K28Z003.datum411.translatedRoot Elkies28.K28Z003.datum412.translatedRoot
    Elkies28.K28Z003.datum410.exponent Elkies28.K28Z003.datum411.exponent Elkies28.K28Z003.datum412.exponent
    Elkies28.K28Z003.datum410.root Elkies28.K28Z003.datum411.root Elkies28.K28Z003.datum412.root
    50827 50828 50829
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum410 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum410 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum410 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum411 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum411 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum411 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum412 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum412 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum412 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50829, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142131) =
      [(50827, 2), (50828, 2), (50829, 2)])

/-- Fully split scalar CSR row 142132, above 624787. -/
theorem row_142132 : ordinaryPi (FullData.A.row (142132 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 624787) := ⟨Elkies28.K28Z003.datum424.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142132 : Fin 149155) 624787
    Elkies28.K28Z003.datum424.translatedRoot Elkies28.K28Z003.datum425.translatedRoot Elkies28.K28Z003.datum426.translatedRoot
    Elkies28.K28Z003.datum424.exponent Elkies28.K28Z003.datum425.exponent Elkies28.K28Z003.datum426.exponent
    Elkies28.K28Z003.datum424.root Elkies28.K28Z003.datum425.root Elkies28.K28Z003.datum426.root
    50841 50842 50843
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum424 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum424 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum424 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum425 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum425 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum425 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum426 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum426 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum426 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50843, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142132) =
      [(50841, 2), (50842, 2), (50843, 2)])

/-- Fully split scalar CSR row 142133, above 624829. -/
theorem row_142133 : ordinaryPi (FullData.A.row (142133 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 624829) := ⟨Elkies28.K28Z003.datum429.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142133 : Fin 149155) 624829
    Elkies28.K28Z003.datum429.translatedRoot Elkies28.K28Z003.datum430.translatedRoot Elkies28.K28Z003.datum431.translatedRoot
    Elkies28.K28Z003.datum429.exponent Elkies28.K28Z003.datum430.exponent Elkies28.K28Z003.datum431.exponent
    Elkies28.K28Z003.datum429.root Elkies28.K28Z003.datum430.root Elkies28.K28Z003.datum431.root
    50846 50847 50848
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum429 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum429 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum429 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum430 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum430 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum430 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum431 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum431 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum431 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50848, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142133) =
      [(50846, 2), (50847, 2), (50848, 2)])

/-- Fully split scalar CSR row 142134, above 625169. -/
theorem row_142134 : ordinaryPi (FullData.A.row (142134 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 625169) := ⟨Elkies28.K28Z003.datum445.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142134 : Fin 149155) 625169
    Elkies28.K28Z003.datum445.translatedRoot Elkies28.K28Z003.datum446.translatedRoot Elkies28.K28Z003.datum447.translatedRoot
    Elkies28.K28Z003.datum445.exponent Elkies28.K28Z003.datum446.exponent Elkies28.K28Z003.datum447.exponent
    Elkies28.K28Z003.datum445.root Elkies28.K28Z003.datum446.root Elkies28.K28Z003.datum447.root
    50862 50863 50864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum445 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum445 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum445 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum446 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum446 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum446 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum447 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum447 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum447 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142134) =
      [(50862, 2), (50863, 2), (50864, 2)])

/-- Fully split scalar CSR row 142135, above 625199. -/
theorem row_142135 : ordinaryPi (FullData.A.row (142135 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 625199) := ⟨Elkies28.K28Z003.datum451.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142135 : Fin 149155) 625199
    Elkies28.K28Z003.datum451.translatedRoot Elkies28.K28Z003.datum452.translatedRoot Elkies28.K28Z003.datum453.translatedRoot
    Elkies28.K28Z003.datum451.exponent Elkies28.K28Z003.datum452.exponent Elkies28.K28Z003.datum453.exponent
    Elkies28.K28Z003.datum451.root Elkies28.K28Z003.datum452.root Elkies28.K28Z003.datum453.root
    50868 50869 50870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum451 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum451 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum451 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum452 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum452 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum452 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum453 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum453 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum453 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142135) =
      [(50868, 2), (50869, 2), (50870, 2)])

/-- Fully split scalar CSR row 142136, above 625253. -/
theorem row_142136 : ordinaryPi (FullData.A.row (142136 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 625253) := ⟨Elkies28.K28Z003.datum456.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142136 : Fin 149155) 625253
    Elkies28.K28Z003.datum456.translatedRoot Elkies28.K28Z003.datum457.translatedRoot Elkies28.K28Z003.datum458.translatedRoot
    Elkies28.K28Z003.datum456.exponent Elkies28.K28Z003.datum457.exponent Elkies28.K28Z003.datum458.exponent
    Elkies28.K28Z003.datum456.root Elkies28.K28Z003.datum457.root Elkies28.K28Z003.datum458.root
    50873 50874 50875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum456 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum456 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum456 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum457 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum457 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum457 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum458 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum458 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum458 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142136) =
      [(50873, 2), (50874, 2), (50875, 2)])

/-- Fully split scalar CSR row 142137, above 625283. -/
theorem row_142137 : ordinaryPi (FullData.A.row (142137 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 625283) := ⟨Elkies28.K28Z003.datum460.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142137 : Fin 149155) 625283
    Elkies28.K28Z003.datum460.translatedRoot Elkies28.K28Z003.datum461.translatedRoot Elkies28.K28Z003.datum462.translatedRoot
    Elkies28.K28Z003.datum460.exponent Elkies28.K28Z003.datum461.exponent Elkies28.K28Z003.datum462.exponent
    Elkies28.K28Z003.datum460.root Elkies28.K28Z003.datum461.root Elkies28.K28Z003.datum462.root
    50877 50878 50879
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum460 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum460 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum460 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum461 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum461 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum461 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum462 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum462 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum462 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50879, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142137) =
      [(50877, 2), (50878, 2), (50879, 2)])

/-- Fully split scalar CSR row 142138, above 625307. -/
theorem row_142138 : ordinaryPi (FullData.A.row (142138 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 625307) := ⟨Elkies28.K28Z003.datum463.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142138 : Fin 149155) 625307
    Elkies28.K28Z003.datum463.translatedRoot Elkies28.K28Z003.datum464.translatedRoot Elkies28.K28Z003.datum465.translatedRoot
    Elkies28.K28Z003.datum463.exponent Elkies28.K28Z003.datum464.exponent Elkies28.K28Z003.datum465.exponent
    Elkies28.K28Z003.datum463.root Elkies28.K28Z003.datum464.root Elkies28.K28Z003.datum465.root
    50880 50881 50882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum463 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum463 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum463 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum464 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum464 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum464 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum465 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum465 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum465 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142138) =
      [(50880, 2), (50881, 2), (50882, 2)])

/-- Fully split scalar CSR row 142139, above 625643. -/
theorem row_142139 : ordinaryPi (FullData.A.row (142139 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 625643) := ⟨Elkies28.K28Z003.datum477.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142139 : Fin 149155) 625643
    Elkies28.K28Z003.datum477.translatedRoot Elkies28.K28Z003.datum478.translatedRoot Elkies28.K28Z003.datum479.translatedRoot
    Elkies28.K28Z003.datum477.exponent Elkies28.K28Z003.datum478.exponent Elkies28.K28Z003.datum479.exponent
    Elkies28.K28Z003.datum477.root Elkies28.K28Z003.datum478.root Elkies28.K28Z003.datum479.root
    50894 50895 50896
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum477 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum477 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum477 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum478 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum478 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum478 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum479 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum479 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum479 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50896, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142139) =
      [(50894, 2), (50895, 2), (50896, 2)])

/-- Fully split scalar CSR row 142140, above 625837. -/
theorem row_142140 : ordinaryPi (FullData.A.row (142140 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 625837) := ⟨Elkies28.K28Z003.datum490.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142140 : Fin 149155) 625837
    Elkies28.K28Z003.datum490.translatedRoot Elkies28.K28Z003.datum491.translatedRoot Elkies28.K28Z003.datum492.translatedRoot
    Elkies28.K28Z003.datum490.exponent Elkies28.K28Z003.datum491.exponent Elkies28.K28Z003.datum492.exponent
    Elkies28.K28Z003.datum490.root Elkies28.K28Z003.datum491.root Elkies28.K28Z003.datum492.root
    50907 50908 50909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum490 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum490 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum490 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum491 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum491 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum491 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum492 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum492 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum492 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142140) =
      [(50907, 2), (50908, 2), (50909, 2)])

/-- Fully split scalar CSR row 142141, above 625927. -/
theorem row_142141 : ordinaryPi (FullData.A.row (142141 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 625927) := ⟨Elkies28.K28Z003.datum498.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142141 : Fin 149155) 625927
    Elkies28.K28Z003.datum498.translatedRoot Elkies28.K28Z003.datum499.translatedRoot Elkies28.K28Z003.datum500.translatedRoot
    Elkies28.K28Z003.datum498.exponent Elkies28.K28Z003.datum499.exponent Elkies28.K28Z003.datum500.exponent
    Elkies28.K28Z003.datum498.root Elkies28.K28Z003.datum499.root Elkies28.K28Z003.datum500.root
    50915 50916 50917
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum498 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum498 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum498 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum499 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum499 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum499 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum500 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum500 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum500 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50917, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142141) =
      [(50915, 2), (50916, 2), (50917, 2)])

/-- Fully split scalar CSR row 142142, above 626033. -/
theorem row_142142 : ordinaryPi (FullData.A.row (142142 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 626033) := ⟨Elkies28.K28Z003.datum505.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142142 : Fin 149155) 626033
    Elkies28.K28Z003.datum505.translatedRoot Elkies28.K28Z003.datum506.translatedRoot Elkies28.K28Z003.datum507.translatedRoot
    Elkies28.K28Z003.datum505.exponent Elkies28.K28Z003.datum506.exponent Elkies28.K28Z003.datum507.exponent
    Elkies28.K28Z003.datum505.root Elkies28.K28Z003.datum506.root Elkies28.K28Z003.datum507.root
    50922 50923 50924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum505 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum505 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum505 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum506 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum506 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum506 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum507 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum507 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum507 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142142) =
      [(50922, 2), (50923, 2), (50924, 2)])

/-- Fully split scalar CSR row 142143, above 626189. -/
theorem row_142143 : ordinaryPi (FullData.A.row (142143 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 626189) := ⟨Elkies28.K28Z003.datum513.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142143 : Fin 149155) 626189
    Elkies28.K28Z003.datum513.translatedRoot Elkies28.K28Z003.datum514.translatedRoot Elkies28.K28Z003.datum515.translatedRoot
    Elkies28.K28Z003.datum513.exponent Elkies28.K28Z003.datum514.exponent Elkies28.K28Z003.datum515.exponent
    Elkies28.K28Z003.datum513.root Elkies28.K28Z003.datum514.root Elkies28.K28Z003.datum515.root
    50930 50931 50932
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum513 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum513 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum513 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum514 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum514 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum514 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum515 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum515 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum515 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50932, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142143) =
      [(50930, 2), (50931, 2), (50932, 2)])

/-- Fully split scalar CSR row 142144, above 626341. -/
theorem row_142144 : ordinaryPi (FullData.A.row (142144 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 626341) := ⟨Elkies28.K28Z003.datum522.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142144 : Fin 149155) 626341
    Elkies28.K28Z003.datum522.translatedRoot Elkies28.K28Z003.datum523.translatedRoot Elkies28.K28Z003.datum524.translatedRoot
    Elkies28.K28Z003.datum522.exponent Elkies28.K28Z003.datum523.exponent Elkies28.K28Z003.datum524.exponent
    Elkies28.K28Z003.datum522.root Elkies28.K28Z003.datum523.root Elkies28.K28Z003.datum524.root
    50939 50940 50941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum522 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum522 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum522 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum523 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum523 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum523 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum524 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum524 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum524 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142144) =
      [(50939, 2), (50940, 2), (50941, 2)])

/-- Fully split scalar CSR row 142145, above 626477. -/
theorem row_142145 : ordinaryPi (FullData.A.row (142145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 626477) := ⟨Elkies28.K28Z003.datum527.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142145 : Fin 149155) 626477
    Elkies28.K28Z003.datum527.translatedRoot Elkies28.K28Z003.datum528.translatedRoot Elkies28.K28Z003.datum529.translatedRoot
    Elkies28.K28Z003.datum527.exponent Elkies28.K28Z003.datum528.exponent Elkies28.K28Z003.datum529.exponent
    Elkies28.K28Z003.datum527.root Elkies28.K28Z003.datum528.root Elkies28.K28Z003.datum529.root
    50944 50945 50946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum527 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum527 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum527 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum528 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum528 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum528 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum529 ∈ Elkies28.K28C254.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum529 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum529 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142145) =
      [(50944, 2), (50945, 2), (50946, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
