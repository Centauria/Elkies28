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
/-- Fully split scalar CSR row 144046, above 782381. -/
theorem row_144046 : ordinaryPi (FullData.A.row (144046 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 782381) := ⟨Elkies28.K28Z015.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144046 : Fin 149155) 782381
    Elkies28.K28Z015.datum031.translatedRoot Elkies28.K28Z015.datum032.translatedRoot Elkies28.K28Z015.datum033.translatedRoot
    Elkies28.K28Z015.datum031.exponent Elkies28.K28Z015.datum032.exponent Elkies28.K28Z015.datum033.exponent
    Elkies28.K28Z015.datum031.root Elkies28.K28Z015.datum032.root Elkies28.K28Z015.datum033.root
    62448 62449 62450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum031 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum031 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum031 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum032 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum032 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum032 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum033 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum033 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum033 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144046) =
      [(62448, 2), (62449, 2), (62450, 2)])

/-- Fully split scalar CSR row 144047, above 782389. -/
theorem row_144047 : ordinaryPi (FullData.A.row (144047 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 782389) := ⟨Elkies28.K28Z015.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144047 : Fin 149155) 782389
    Elkies28.K28Z015.datum034.translatedRoot Elkies28.K28Z015.datum035.translatedRoot Elkies28.K28Z015.datum036.translatedRoot
    Elkies28.K28Z015.datum034.exponent Elkies28.K28Z015.datum035.exponent Elkies28.K28Z015.datum036.exponent
    Elkies28.K28Z015.datum034.root Elkies28.K28Z015.datum035.root Elkies28.K28Z015.datum036.root
    62451 62452 62453
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum034 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum034 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum034 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum035 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum035 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum035 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum036 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum036 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum036 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62453, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144047) =
      [(62451, 2), (62452, 2), (62453, 2)])

/-- Fully split scalar CSR row 144048, above 782501. -/
theorem row_144048 : ordinaryPi (FullData.A.row (144048 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 782501) := ⟨Elkies28.K28Z015.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144048 : Fin 149155) 782501
    Elkies28.K28Z015.datum043.translatedRoot Elkies28.K28Z015.datum044.translatedRoot Elkies28.K28Z015.datum045.translatedRoot
    Elkies28.K28Z015.datum043.exponent Elkies28.K28Z015.datum044.exponent Elkies28.K28Z015.datum045.exponent
    Elkies28.K28Z015.datum043.root Elkies28.K28Z015.datum044.root Elkies28.K28Z015.datum045.root
    62460 62461 62462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum043 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum043 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum043 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum044 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum044 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum044 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum045 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum045 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum045 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144048) =
      [(62460, 2), (62461, 2), (62462, 2)])

/-- Fully split scalar CSR row 144049, above 782641. -/
theorem row_144049 : ordinaryPi (FullData.A.row (144049 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 782641) := ⟨Elkies28.K28Z015.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144049 : Fin 149155) 782641
    Elkies28.K28Z015.datum048.translatedRoot Elkies28.K28Z015.datum049.translatedRoot Elkies28.K28Z015.datum050.translatedRoot
    Elkies28.K28Z015.datum048.exponent Elkies28.K28Z015.datum049.exponent Elkies28.K28Z015.datum050.exponent
    Elkies28.K28Z015.datum048.root Elkies28.K28Z015.datum049.root Elkies28.K28Z015.datum050.root
    62465 62466 62467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum048 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum048 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum048 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum049 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum049 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum049 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum050 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum050 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum050 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144049) =
      [(62465, 2), (62466, 2), (62467, 2)])

/-- Fully split scalar CSR row 144050, above 782711. -/
theorem row_144050 : ordinaryPi (FullData.A.row (144050 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 782711) := ⟨Elkies28.K28Z015.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144050 : Fin 149155) 782711
    Elkies28.K28Z015.datum056.translatedRoot Elkies28.K28Z015.datum057.translatedRoot Elkies28.K28Z015.datum058.translatedRoot
    Elkies28.K28Z015.datum056.exponent Elkies28.K28Z015.datum057.exponent Elkies28.K28Z015.datum058.exponent
    Elkies28.K28Z015.datum056.root Elkies28.K28Z015.datum057.root Elkies28.K28Z015.datum058.root
    62473 62474 62475
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum056 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum056 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum056 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum057 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum057 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum057 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum058 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum058 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum058 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62475, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144050) =
      [(62473, 2), (62474, 2), (62475, 2)])

/-- Fully split scalar CSR row 144051, above 783131. -/
theorem row_144051 : ordinaryPi (FullData.A.row (144051 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 783131) := ⟨Elkies28.K28Z015.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144051 : Fin 149155) 783131
    Elkies28.K28Z015.datum074.translatedRoot Elkies28.K28Z015.datum075.translatedRoot Elkies28.K28Z015.datum076.translatedRoot
    Elkies28.K28Z015.datum074.exponent Elkies28.K28Z015.datum075.exponent Elkies28.K28Z015.datum076.exponent
    Elkies28.K28Z015.datum074.root Elkies28.K28Z015.datum075.root Elkies28.K28Z015.datum076.root
    62491 62492 62493
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum074 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum074 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum074 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum075 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum075 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum075 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum076 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum076 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum076 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62493, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144051) =
      [(62491, 2), (62492, 2), (62493, 2)])

/-- Fully split scalar CSR row 144052, above 783193. -/
theorem row_144052 : ordinaryPi (FullData.A.row (144052 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 783193) := ⟨Elkies28.K28Z015.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144052 : Fin 149155) 783193
    Elkies28.K28Z015.datum080.translatedRoot Elkies28.K28Z015.datum081.translatedRoot Elkies28.K28Z015.datum082.translatedRoot
    Elkies28.K28Z015.datum080.exponent Elkies28.K28Z015.datum081.exponent Elkies28.K28Z015.datum082.exponent
    Elkies28.K28Z015.datum080.root Elkies28.K28Z015.datum081.root Elkies28.K28Z015.datum082.root
    62497 62498 62499
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum080 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum080 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum080 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum081 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum081 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum081 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum082 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum082 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum082 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62499, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144052) =
      [(62497, 2), (62498, 2), (62499, 2)])

/-- Fully split scalar CSR row 144053, above 783257. -/
theorem row_144053 : ordinaryPi (FullData.A.row (144053 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 783257) := ⟨Elkies28.K28Z015.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144053 : Fin 149155) 783257
    Elkies28.K28Z015.datum085.translatedRoot Elkies28.K28Z015.datum086.translatedRoot Elkies28.K28Z015.datum087.translatedRoot
    Elkies28.K28Z015.datum085.exponent Elkies28.K28Z015.datum086.exponent Elkies28.K28Z015.datum087.exponent
    Elkies28.K28Z015.datum085.root Elkies28.K28Z015.datum086.root Elkies28.K28Z015.datum087.root
    62502 62503 62504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum085 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum085 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum085 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum086 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum086 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum086 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum087 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum087 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum087 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144053) =
      [(62502, 2), (62503, 2), (62504, 2)])

/-- Fully split scalar CSR row 144054, above 783269. -/
theorem row_144054 : ordinaryPi (FullData.A.row (144054 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 783269) := ⟨Elkies28.K28Z015.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144054 : Fin 149155) 783269
    Elkies28.K28Z015.datum089.translatedRoot Elkies28.K28Z015.datum090.translatedRoot Elkies28.K28Z015.datum091.translatedRoot
    Elkies28.K28Z015.datum089.exponent Elkies28.K28Z015.datum090.exponent Elkies28.K28Z015.datum091.exponent
    Elkies28.K28Z015.datum089.root Elkies28.K28Z015.datum090.root Elkies28.K28Z015.datum091.root
    62506 62507 62508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum089 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum089 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum089 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum090 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum090 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum090 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum091 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum091 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum091 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144054) =
      [(62506, 2), (62507, 2), (62508, 2)])

/-- Fully split scalar CSR row 144055, above 783373. -/
theorem row_144055 : ordinaryPi (FullData.A.row (144055 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 783373) := ⟨Elkies28.K28Z015.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144055 : Fin 149155) 783373
    Elkies28.K28Z015.datum096.translatedRoot Elkies28.K28Z015.datum097.translatedRoot Elkies28.K28Z015.datum098.translatedRoot
    Elkies28.K28Z015.datum096.exponent Elkies28.K28Z015.datum097.exponent Elkies28.K28Z015.datum098.exponent
    Elkies28.K28Z015.datum096.root Elkies28.K28Z015.datum097.root Elkies28.K28Z015.datum098.root
    62513 62514 62515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum096 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum096 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum096 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum097 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum097 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum097 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum098 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum098 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum098 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144055) =
      [(62513, 2), (62514, 2), (62515, 2)])

/-- Fully split scalar CSR row 144056, above 783379. -/
theorem row_144056 : ordinaryPi (FullData.A.row (144056 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 783379) := ⟨Elkies28.K28Z015.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144056 : Fin 149155) 783379
    Elkies28.K28Z015.datum099.translatedRoot Elkies28.K28Z015.datum100.translatedRoot Elkies28.K28Z015.datum101.translatedRoot
    Elkies28.K28Z015.datum099.exponent Elkies28.K28Z015.datum100.exponent Elkies28.K28Z015.datum101.exponent
    Elkies28.K28Z015.datum099.root Elkies28.K28Z015.datum100.root Elkies28.K28Z015.datum101.root
    62516 62517 62518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum099 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum099 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum099 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum100 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum100 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum100 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum101 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum101 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum101 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144056) =
      [(62516, 2), (62517, 2), (62518, 2)])

/-- Fully split scalar CSR row 144057, above 783737. -/
theorem row_144057 : ordinaryPi (FullData.A.row (144057 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 783737) := ⟨Elkies28.K28Z015.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144057 : Fin 149155) 783737
    Elkies28.K28Z015.datum117.translatedRoot Elkies28.K28Z015.datum118.translatedRoot Elkies28.K28Z015.datum119.translatedRoot
    Elkies28.K28Z015.datum117.exponent Elkies28.K28Z015.datum118.exponent Elkies28.K28Z015.datum119.exponent
    Elkies28.K28Z015.datum117.root Elkies28.K28Z015.datum118.root Elkies28.K28Z015.datum119.root
    62534 62535 62536
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum117 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum117 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum117 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum118 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum118 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum118 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum119 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum119 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum119 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62536, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144057) =
      [(62534, 2), (62535, 2), (62536, 2)])

/-- Fully split scalar CSR row 144058, above 783743. -/
theorem row_144058 : ordinaryPi (FullData.A.row (144058 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 783743) := ⟨Elkies28.K28Z015.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144058 : Fin 149155) 783743
    Elkies28.K28Z015.datum120.translatedRoot Elkies28.K28Z015.datum121.translatedRoot Elkies28.K28Z015.datum122.translatedRoot
    Elkies28.K28Z015.datum120.exponent Elkies28.K28Z015.datum121.exponent Elkies28.K28Z015.datum122.exponent
    Elkies28.K28Z015.datum120.root Elkies28.K28Z015.datum121.root Elkies28.K28Z015.datum122.root
    62537 62538 62539
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum120 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum120 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum120 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum121 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum121 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum121 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum122 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum122 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum122 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62539, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144058) =
      [(62537, 2), (62538, 2), (62539, 2)])

/-- Fully split scalar CSR row 144059, above 783787. -/
theorem row_144059 : ordinaryPi (FullData.A.row (144059 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 783787) := ⟨Elkies28.K28Z015.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144059 : Fin 149155) 783787
    Elkies28.K28Z015.datum125.translatedRoot Elkies28.K28Z015.datum126.translatedRoot Elkies28.K28Z015.datum127.translatedRoot
    Elkies28.K28Z015.datum125.exponent Elkies28.K28Z015.datum126.exponent Elkies28.K28Z015.datum127.exponent
    Elkies28.K28Z015.datum125.root Elkies28.K28Z015.datum126.root Elkies28.K28Z015.datum127.root
    62542 62543 62544
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum125 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum125 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum125 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum126 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum126 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum126 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum127 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum127 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum127 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62544, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144059) =
      [(62542, 2), (62543, 2), (62544, 2)])

/-- Fully split scalar CSR row 144060, above 783799. -/
theorem row_144060 : ordinaryPi (FullData.A.row (144060 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 783799) := ⟨Elkies28.K28Z015.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144060 : Fin 149155) 783799
    Elkies28.K28Z015.datum130.translatedRoot Elkies28.K28Z015.datum131.translatedRoot Elkies28.K28Z015.datum132.translatedRoot
    Elkies28.K28Z015.datum130.exponent Elkies28.K28Z015.datum131.exponent Elkies28.K28Z015.datum132.exponent
    Elkies28.K28Z015.datum130.root Elkies28.K28Z015.datum131.root Elkies28.K28Z015.datum132.root
    62547 62548 62549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum130 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum130 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum130 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum131 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum131 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum131 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum132 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum132 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum132 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144060) =
      [(62547, 2), (62548, 2), (62549, 2)])

/-- Fully split scalar CSR row 144061, above 784009. -/
theorem row_144061 : ordinaryPi (FullData.A.row (144061 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784009) := ⟨Elkies28.K28Z015.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144061 : Fin 149155) 784009
    Elkies28.K28Z015.datum138.translatedRoot Elkies28.K28Z015.datum139.translatedRoot Elkies28.K28Z015.datum140.translatedRoot
    Elkies28.K28Z015.datum138.exponent Elkies28.K28Z015.datum139.exponent Elkies28.K28Z015.datum140.exponent
    Elkies28.K28Z015.datum138.root Elkies28.K28Z015.datum139.root Elkies28.K28Z015.datum140.root
    62555 62556 62557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum138 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum138 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum138 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum139 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum139 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum139 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum140 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum140 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum140 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144061) =
      [(62555, 2), (62556, 2), (62557, 2)])

/-- Fully split scalar CSR row 144062, above 784061. -/
theorem row_144062 : ordinaryPi (FullData.A.row (144062 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784061) := ⟨Elkies28.K28Z015.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144062 : Fin 149155) 784061
    Elkies28.K28Z015.datum141.translatedRoot Elkies28.K28Z015.datum142.translatedRoot Elkies28.K28Z015.datum143.translatedRoot
    Elkies28.K28Z015.datum141.exponent Elkies28.K28Z015.datum142.exponent Elkies28.K28Z015.datum143.exponent
    Elkies28.K28Z015.datum141.root Elkies28.K28Z015.datum142.root Elkies28.K28Z015.datum143.root
    62558 62559 62560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum141 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum141 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum141 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum142 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum142 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum142 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum143 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum143 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum143 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144062) =
      [(62558, 2), (62559, 2), (62560, 2)])

/-- Fully split scalar CSR row 144063, above 784129. -/
theorem row_144063 : ordinaryPi (FullData.A.row (144063 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784129) := ⟨Elkies28.K28Z015.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144063 : Fin 149155) 784129
    Elkies28.K28Z015.datum148.translatedRoot Elkies28.K28Z015.datum149.translatedRoot Elkies28.K28Z015.datum150.translatedRoot
    Elkies28.K28Z015.datum148.exponent Elkies28.K28Z015.datum149.exponent Elkies28.K28Z015.datum150.exponent
    Elkies28.K28Z015.datum148.root Elkies28.K28Z015.datum149.root Elkies28.K28Z015.datum150.root
    62565 62566 62567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum148 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum148 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum148 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum149 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum149 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum149 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum150 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum150 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum150 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144063) =
      [(62565, 2), (62566, 2), (62567, 2)])

/-- Fully split scalar CSR row 144064, above 784249. -/
theorem row_144064 : ordinaryPi (FullData.A.row (144064 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784249) := ⟨Elkies28.K28Z015.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144064 : Fin 149155) 784249
    Elkies28.K28Z015.datum154.translatedRoot Elkies28.K28Z015.datum155.translatedRoot Elkies28.K28Z015.datum156.translatedRoot
    Elkies28.K28Z015.datum154.exponent Elkies28.K28Z015.datum155.exponent Elkies28.K28Z015.datum156.exponent
    Elkies28.K28Z015.datum154.root Elkies28.K28Z015.datum155.root Elkies28.K28Z015.datum156.root
    62571 62572 62573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum154 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum154 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum154 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum155 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum155 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum155 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum156 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum156 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum156 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144064) =
      [(62571, 2), (62572, 2), (62573, 2)])

/-- Fully split scalar CSR row 144065, above 784283. -/
theorem row_144065 : ordinaryPi (FullData.A.row (144065 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784283) := ⟨Elkies28.K28Z015.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144065 : Fin 149155) 784283
    Elkies28.K28Z015.datum157.translatedRoot Elkies28.K28Z015.datum158.translatedRoot Elkies28.K28Z015.datum159.translatedRoot
    Elkies28.K28Z015.datum157.exponent Elkies28.K28Z015.datum158.exponent Elkies28.K28Z015.datum159.exponent
    Elkies28.K28Z015.datum157.root Elkies28.K28Z015.datum158.root Elkies28.K28Z015.datum159.root
    62574 62575 62576
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum157 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum157 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum157 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum158 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum158 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum158 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum159 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum159 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum159 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62576, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144065) =
      [(62574, 2), (62575, 2), (62576, 2)])

/-- Fully split scalar CSR row 144066, above 784321. -/
theorem row_144066 : ordinaryPi (FullData.A.row (144066 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784321) := ⟨Elkies28.K28Z015.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144066 : Fin 149155) 784321
    Elkies28.K28Z015.datum162.translatedRoot Elkies28.K28Z015.datum163.translatedRoot Elkies28.K28Z015.datum164.translatedRoot
    Elkies28.K28Z015.datum162.exponent Elkies28.K28Z015.datum163.exponent Elkies28.K28Z015.datum164.exponent
    Elkies28.K28Z015.datum162.root Elkies28.K28Z015.datum163.root Elkies28.K28Z015.datum164.root
    62579 62580 62581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum162 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum162 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum162 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum163 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum163 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum163 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum164 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum164 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum164 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144066) =
      [(62579, 2), (62580, 2), (62581, 2)])

/-- Fully split scalar CSR row 144067, above 784351. -/
theorem row_144067 : ordinaryPi (FullData.A.row (144067 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784351) := ⟨Elkies28.K28Z015.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144067 : Fin 149155) 784351
    Elkies28.K28Z015.datum165.translatedRoot Elkies28.K28Z015.datum166.translatedRoot Elkies28.K28Z015.datum167.translatedRoot
    Elkies28.K28Z015.datum165.exponent Elkies28.K28Z015.datum166.exponent Elkies28.K28Z015.datum167.exponent
    Elkies28.K28Z015.datum165.root Elkies28.K28Z015.datum166.root Elkies28.K28Z015.datum167.root
    62582 62583 62584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum165 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum165 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum165 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum166 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum166 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum166 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum167 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum167 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum167 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144067) =
      [(62582, 2), (62583, 2), (62584, 2)])

/-- Fully split scalar CSR row 144068, above 784411. -/
theorem row_144068 : ordinaryPi (FullData.A.row (144068 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784411) := ⟨Elkies28.K28Z015.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144068 : Fin 149155) 784411
    Elkies28.K28Z015.datum170.translatedRoot Elkies28.K28Z015.datum171.translatedRoot Elkies28.K28Z015.datum172.translatedRoot
    Elkies28.K28Z015.datum170.exponent Elkies28.K28Z015.datum171.exponent Elkies28.K28Z015.datum172.exponent
    Elkies28.K28Z015.datum170.root Elkies28.K28Z015.datum171.root Elkies28.K28Z015.datum172.root
    62587 62588 62589
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum170 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum170 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum170 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum171 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum171 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum171 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum172 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum172 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum172 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62589, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144068) =
      [(62587, 2), (62588, 2), (62589, 2)])

/-- Fully split scalar CSR row 144069, above 784447. -/
theorem row_144069 : ordinaryPi (FullData.A.row (144069 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784447) := ⟨Elkies28.K28Z015.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144069 : Fin 149155) 784447
    Elkies28.K28Z015.datum173.translatedRoot Elkies28.K28Z015.datum174.translatedRoot Elkies28.K28Z015.datum175.translatedRoot
    Elkies28.K28Z015.datum173.exponent Elkies28.K28Z015.datum174.exponent Elkies28.K28Z015.datum175.exponent
    Elkies28.K28Z015.datum173.root Elkies28.K28Z015.datum174.root Elkies28.K28Z015.datum175.root
    62590 62591 62592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum173 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum173 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum173 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum174 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum174 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum174 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum175 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum175 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum175 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144069) =
      [(62590, 2), (62591, 2), (62592, 2)])

/-- Fully split scalar CSR row 144070, above 784457. -/
theorem row_144070 : ordinaryPi (FullData.A.row (144070 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784457) := ⟨Elkies28.K28Z015.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144070 : Fin 149155) 784457
    Elkies28.K28Z015.datum177.translatedRoot Elkies28.K28Z015.datum178.translatedRoot Elkies28.K28Z015.datum179.translatedRoot
    Elkies28.K28Z015.datum177.exponent Elkies28.K28Z015.datum178.exponent Elkies28.K28Z015.datum179.exponent
    Elkies28.K28Z015.datum177.root Elkies28.K28Z015.datum178.root Elkies28.K28Z015.datum179.root
    62594 62595 62596
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum177 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum177 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum177 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum178 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum178 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum178 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum179 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum179 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum179 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62596, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144070) =
      [(62594, 2), (62595, 2), (62596, 2)])

/-- Fully split scalar CSR row 144071, above 784471. -/
theorem row_144071 : ordinaryPi (FullData.A.row (144071 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784471) := ⟨Elkies28.K28Z015.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144071 : Fin 149155) 784471
    Elkies28.K28Z015.datum181.translatedRoot Elkies28.K28Z015.datum182.translatedRoot Elkies28.K28Z015.datum183.translatedRoot
    Elkies28.K28Z015.datum181.exponent Elkies28.K28Z015.datum182.exponent Elkies28.K28Z015.datum183.exponent
    Elkies28.K28Z015.datum181.root Elkies28.K28Z015.datum182.root Elkies28.K28Z015.datum183.root
    62598 62599 62600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum181 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum181 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum181 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum182 ∈ Elkies28.K28C312.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum182 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum182 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum183 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum183 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum183 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144071) =
      [(62598, 2), (62599, 2), (62600, 2)])

/-- Fully split scalar CSR row 144072, above 784513. -/
theorem row_144072 : ordinaryPi (FullData.A.row (144072 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784513) := ⟨Elkies28.K28Z015.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144072 : Fin 149155) 784513
    Elkies28.K28Z015.datum185.translatedRoot Elkies28.K28Z015.datum186.translatedRoot Elkies28.K28Z015.datum187.translatedRoot
    Elkies28.K28Z015.datum185.exponent Elkies28.K28Z015.datum186.exponent Elkies28.K28Z015.datum187.exponent
    Elkies28.K28Z015.datum185.root Elkies28.K28Z015.datum186.root Elkies28.K28Z015.datum187.root
    62602 62603 62604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum185 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum185 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum185 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum186 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum186 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum186 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum187 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum187 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum187 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144072) =
      [(62602, 2), (62603, 2), (62604, 2)])

/-- Fully split scalar CSR row 144073, above 784543. -/
theorem row_144073 : ordinaryPi (FullData.A.row (144073 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784543) := ⟨Elkies28.K28Z015.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144073 : Fin 149155) 784543
    Elkies28.K28Z015.datum189.translatedRoot Elkies28.K28Z015.datum190.translatedRoot Elkies28.K28Z015.datum191.translatedRoot
    Elkies28.K28Z015.datum189.exponent Elkies28.K28Z015.datum190.exponent Elkies28.K28Z015.datum191.exponent
    Elkies28.K28Z015.datum189.root Elkies28.K28Z015.datum190.root Elkies28.K28Z015.datum191.root
    62606 62607 62608
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum189 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum189 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum189 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum190 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum190 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum190 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum191 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum191 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum191 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62608, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144073) =
      [(62606, 2), (62607, 2), (62608, 2)])

/-- Fully split scalar CSR row 144074, above 784627. -/
theorem row_144074 : ordinaryPi (FullData.A.row (144074 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784627) := ⟨Elkies28.K28Z015.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144074 : Fin 149155) 784627
    Elkies28.K28Z015.datum195.translatedRoot Elkies28.K28Z015.datum196.translatedRoot Elkies28.K28Z015.datum197.translatedRoot
    Elkies28.K28Z015.datum195.exponent Elkies28.K28Z015.datum196.exponent Elkies28.K28Z015.datum197.exponent
    Elkies28.K28Z015.datum195.root Elkies28.K28Z015.datum196.root Elkies28.K28Z015.datum197.root
    62612 62613 62614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum195 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum195 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum195 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum196 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum196 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum196 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum197 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum197 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum197 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144074) =
      [(62612, 2), (62613, 2), (62614, 2)])

/-- Fully split scalar CSR row 144075, above 784661. -/
theorem row_144075 : ordinaryPi (FullData.A.row (144075 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784661) := ⟨Elkies28.K28Z015.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144075 : Fin 149155) 784661
    Elkies28.K28Z015.datum199.translatedRoot Elkies28.K28Z015.datum200.translatedRoot Elkies28.K28Z015.datum201.translatedRoot
    Elkies28.K28Z015.datum199.exponent Elkies28.K28Z015.datum200.exponent Elkies28.K28Z015.datum201.exponent
    Elkies28.K28Z015.datum199.root Elkies28.K28Z015.datum200.root Elkies28.K28Z015.datum201.root
    62616 62617 62618
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum199 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum199 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum199 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum200 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum200 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum200 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum201 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum201 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum201 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62618, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144075) =
      [(62616, 2), (62617, 2), (62618, 2)])

/-- Fully split scalar CSR row 144076, above 784753. -/
theorem row_144076 : ordinaryPi (FullData.A.row (144076 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784753) := ⟨Elkies28.K28Z015.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144076 : Fin 149155) 784753
    Elkies28.K28Z015.datum203.translatedRoot Elkies28.K28Z015.datum204.translatedRoot Elkies28.K28Z015.datum205.translatedRoot
    Elkies28.K28Z015.datum203.exponent Elkies28.K28Z015.datum204.exponent Elkies28.K28Z015.datum205.exponent
    Elkies28.K28Z015.datum203.root Elkies28.K28Z015.datum204.root Elkies28.K28Z015.datum205.root
    62620 62621 62622
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum203 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum203 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum203 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum204 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum204 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum204 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum205 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum205 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum205 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62622, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144076) =
      [(62620, 2), (62621, 2), (62622, 2)])

/-- Fully split scalar CSR row 144077, above 784831. -/
theorem row_144077 : ordinaryPi (FullData.A.row (144077 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784831) := ⟨Elkies28.K28Z015.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144077 : Fin 149155) 784831
    Elkies28.K28Z015.datum207.translatedRoot Elkies28.K28Z015.datum208.translatedRoot Elkies28.K28Z015.datum209.translatedRoot
    Elkies28.K28Z015.datum207.exponent Elkies28.K28Z015.datum208.exponent Elkies28.K28Z015.datum209.exponent
    Elkies28.K28Z015.datum207.root Elkies28.K28Z015.datum208.root Elkies28.K28Z015.datum209.root
    62624 62625 62626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum207 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum207 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum207 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum208 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum208 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum208 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum209 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum209 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum209 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144077) =
      [(62624, 2), (62625, 2), (62626, 2)])

/-- Fully split scalar CSR row 144078, above 784841. -/
theorem row_144078 : ordinaryPi (FullData.A.row (144078 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784841) := ⟨Elkies28.K28Z015.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144078 : Fin 149155) 784841
    Elkies28.K28Z015.datum211.translatedRoot Elkies28.K28Z015.datum212.translatedRoot Elkies28.K28Z015.datum213.translatedRoot
    Elkies28.K28Z015.datum211.exponent Elkies28.K28Z015.datum212.exponent Elkies28.K28Z015.datum213.exponent
    Elkies28.K28Z015.datum211.root Elkies28.K28Z015.datum212.root Elkies28.K28Z015.datum213.root
    62628 62629 62630
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum211 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum211 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum211 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum212 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum212 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum212 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum213 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum213 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum213 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62630, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144078) =
      [(62628, 2), (62629, 2), (62630, 2)])

/-- Fully split scalar CSR row 144079, above 784897. -/
theorem row_144079 : ordinaryPi (FullData.A.row (144079 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 784897) := ⟨Elkies28.K28Z015.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144079 : Fin 149155) 784897
    Elkies28.K28Z015.datum215.translatedRoot Elkies28.K28Z015.datum216.translatedRoot Elkies28.K28Z015.datum217.translatedRoot
    Elkies28.K28Z015.datum215.exponent Elkies28.K28Z015.datum216.exponent Elkies28.K28Z015.datum217.exponent
    Elkies28.K28Z015.datum215.root Elkies28.K28Z015.datum216.root Elkies28.K28Z015.datum217.root
    62632 62633 62634
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum215 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum215 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum215 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum216 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum216 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum216 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum217 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum217 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum217 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62634, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144079) =
      [(62632, 2), (62633, 2), (62634, 2)])

/-- Fully split scalar CSR row 144080, above 785033. -/
theorem row_144080 : ordinaryPi (FullData.A.row (144080 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785033) := ⟨Elkies28.K28Z015.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144080 : Fin 149155) 785033
    Elkies28.K28Z015.datum221.translatedRoot Elkies28.K28Z015.datum222.translatedRoot Elkies28.K28Z015.datum223.translatedRoot
    Elkies28.K28Z015.datum221.exponent Elkies28.K28Z015.datum222.exponent Elkies28.K28Z015.datum223.exponent
    Elkies28.K28Z015.datum221.root Elkies28.K28Z015.datum222.root Elkies28.K28Z015.datum223.root
    62638 62639 62640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum221 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum221 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum221 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum222 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum222 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum222 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum223 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum223 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum223 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144080) =
      [(62638, 2), (62639, 2), (62640, 2)])

/-- Fully split scalar CSR row 144081, above 785119. -/
theorem row_144081 : ordinaryPi (FullData.A.row (144081 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785119) := ⟨Elkies28.K28Z015.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144081 : Fin 149155) 785119
    Elkies28.K28Z015.datum227.translatedRoot Elkies28.K28Z015.datum228.translatedRoot Elkies28.K28Z015.datum229.translatedRoot
    Elkies28.K28Z015.datum227.exponent Elkies28.K28Z015.datum228.exponent Elkies28.K28Z015.datum229.exponent
    Elkies28.K28Z015.datum227.root Elkies28.K28Z015.datum228.root Elkies28.K28Z015.datum229.root
    62644 62645 62646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum227 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum227 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum227 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum228 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum228 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum228 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum229 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum229 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum229 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144081) =
      [(62644, 2), (62645, 2), (62646, 2)])

/-- Fully split scalar CSR row 144082, above 785123. -/
theorem row_144082 : ordinaryPi (FullData.A.row (144082 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785123) := ⟨Elkies28.K28Z015.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144082 : Fin 149155) 785123
    Elkies28.K28Z015.datum230.translatedRoot Elkies28.K28Z015.datum231.translatedRoot Elkies28.K28Z015.datum232.translatedRoot
    Elkies28.K28Z015.datum230.exponent Elkies28.K28Z015.datum231.exponent Elkies28.K28Z015.datum232.exponent
    Elkies28.K28Z015.datum230.root Elkies28.K28Z015.datum231.root Elkies28.K28Z015.datum232.root
    62647 62648 62649
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum230 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum230 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum230 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum231 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum231 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum231 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum232 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum232 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum232 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62649, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144082) =
      [(62647, 2), (62648, 2), (62649, 2)])

/-- Fully split scalar CSR row 144083, above 785207. -/
theorem row_144083 : ordinaryPi (FullData.A.row (144083 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785207) := ⟨Elkies28.K28Z015.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144083 : Fin 149155) 785207
    Elkies28.K28Z015.datum239.translatedRoot Elkies28.K28Z015.datum240.translatedRoot Elkies28.K28Z015.datum241.translatedRoot
    Elkies28.K28Z015.datum239.exponent Elkies28.K28Z015.datum240.exponent Elkies28.K28Z015.datum241.exponent
    Elkies28.K28Z015.datum239.root Elkies28.K28Z015.datum240.root Elkies28.K28Z015.datum241.root
    62656 62657 62658
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum239 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum239 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum239 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum240 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum240 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum240 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum241 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum241 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum241 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62658, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144083) =
      [(62656, 2), (62657, 2), (62658, 2)])

/-- Fully split scalar CSR row 144084, above 785221. -/
theorem row_144084 : ordinaryPi (FullData.A.row (144084 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785221) := ⟨Elkies28.K28Z015.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144084 : Fin 149155) 785221
    Elkies28.K28Z015.datum243.translatedRoot Elkies28.K28Z015.datum244.translatedRoot Elkies28.K28Z015.datum245.translatedRoot
    Elkies28.K28Z015.datum243.exponent Elkies28.K28Z015.datum244.exponent Elkies28.K28Z015.datum245.exponent
    Elkies28.K28Z015.datum243.root Elkies28.K28Z015.datum244.root Elkies28.K28Z015.datum245.root
    62660 62661 62662
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum243 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum243 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum243 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum244 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum244 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum244 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum245 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum245 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum245 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62662, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144084) =
      [(62660, 2), (62661, 2), (62662, 2)])

/-- Fully split scalar CSR row 144085, above 785287. -/
theorem row_144085 : ordinaryPi (FullData.A.row (144085 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785287) := ⟨Elkies28.K28Z015.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144085 : Fin 149155) 785287
    Elkies28.K28Z015.datum246.translatedRoot Elkies28.K28Z015.datum247.translatedRoot Elkies28.K28Z015.datum248.translatedRoot
    Elkies28.K28Z015.datum246.exponent Elkies28.K28Z015.datum247.exponent Elkies28.K28Z015.datum248.exponent
    Elkies28.K28Z015.datum246.root Elkies28.K28Z015.datum247.root Elkies28.K28Z015.datum248.root
    62663 62664 62665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum246 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum246 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum246 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum247 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum247 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum247 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum248 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum248 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum248 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144085) =
      [(62663, 2), (62664, 2), (62665, 2)])

/-- Fully split scalar CSR row 144086, above 785293. -/
theorem row_144086 : ordinaryPi (FullData.A.row (144086 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785293) := ⟨Elkies28.K28Z015.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144086 : Fin 149155) 785293
    Elkies28.K28Z015.datum249.translatedRoot Elkies28.K28Z015.datum250.translatedRoot Elkies28.K28Z015.datum251.translatedRoot
    Elkies28.K28Z015.datum249.exponent Elkies28.K28Z015.datum250.exponent Elkies28.K28Z015.datum251.exponent
    Elkies28.K28Z015.datum249.root Elkies28.K28Z015.datum250.root Elkies28.K28Z015.datum251.root
    62666 62667 62668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum249 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum249 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum249 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum250 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum250 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum250 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum251 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum251 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum251 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144086) =
      [(62666, 2), (62667, 2), (62668, 2)])

/-- Fully split scalar CSR row 144087, above 785333. -/
theorem row_144087 : ordinaryPi (FullData.A.row (144087 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785333) := ⟨Elkies28.K28Z015.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144087 : Fin 149155) 785333
    Elkies28.K28Z015.datum253.translatedRoot Elkies28.K28Z015.datum254.translatedRoot Elkies28.K28Z015.datum255.translatedRoot
    Elkies28.K28Z015.datum253.exponent Elkies28.K28Z015.datum254.exponent Elkies28.K28Z015.datum255.exponent
    Elkies28.K28Z015.datum253.root Elkies28.K28Z015.datum254.root Elkies28.K28Z015.datum255.root
    62670 62671 62672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum253 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum253 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum253 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum254 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum254 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum254 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum255 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum255 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum255 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144087) =
      [(62670, 2), (62671, 2), (62672, 2)])

/-- Fully split scalar CSR row 144088, above 785357. -/
theorem row_144088 : ordinaryPi (FullData.A.row (144088 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785357) := ⟨Elkies28.K28Z015.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144088 : Fin 149155) 785357
    Elkies28.K28Z015.datum259.translatedRoot Elkies28.K28Z015.datum260.translatedRoot Elkies28.K28Z015.datum261.translatedRoot
    Elkies28.K28Z015.datum259.exponent Elkies28.K28Z015.datum260.exponent Elkies28.K28Z015.datum261.exponent
    Elkies28.K28Z015.datum259.root Elkies28.K28Z015.datum260.root Elkies28.K28Z015.datum261.root
    62676 62677 62678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum259 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum259 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum259 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum260 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum260 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum260 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum261 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum261 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum261 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144088) =
      [(62676, 2), (62677, 2), (62678, 2)])

/-- Fully split scalar CSR row 144089, above 785431. -/
theorem row_144089 : ordinaryPi (FullData.A.row (144089 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785431) := ⟨Elkies28.K28Z015.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144089 : Fin 149155) 785431
    Elkies28.K28Z015.datum264.translatedRoot Elkies28.K28Z015.datum265.translatedRoot Elkies28.K28Z015.datum266.translatedRoot
    Elkies28.K28Z015.datum264.exponent Elkies28.K28Z015.datum265.exponent Elkies28.K28Z015.datum266.exponent
    Elkies28.K28Z015.datum264.root Elkies28.K28Z015.datum265.root Elkies28.K28Z015.datum266.root
    62681 62682 62683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum264 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum264 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum264 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum265 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum265 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum265 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum266 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum266 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum266 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144089) =
      [(62681, 2), (62682, 2), (62683, 2)])

/-- Fully split scalar CSR row 144090, above 785461. -/
theorem row_144090 : ordinaryPi (FullData.A.row (144090 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785461) := ⟨Elkies28.K28Z015.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144090 : Fin 149155) 785461
    Elkies28.K28Z015.datum268.translatedRoot Elkies28.K28Z015.datum269.translatedRoot Elkies28.K28Z015.datum270.translatedRoot
    Elkies28.K28Z015.datum268.exponent Elkies28.K28Z015.datum269.exponent Elkies28.K28Z015.datum270.exponent
    Elkies28.K28Z015.datum268.root Elkies28.K28Z015.datum269.root Elkies28.K28Z015.datum270.root
    62685 62686 62687
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum268 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum268 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum268 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum269 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum269 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum269 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum270 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum270 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum270 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62687, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144090) =
      [(62685, 2), (62686, 2), (62687, 2)])

/-- Fully split scalar CSR row 144091, above 785623. -/
theorem row_144091 : ordinaryPi (FullData.A.row (144091 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785623) := ⟨Elkies28.K28Z015.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144091 : Fin 149155) 785623
    Elkies28.K28Z015.datum278.translatedRoot Elkies28.K28Z015.datum279.translatedRoot Elkies28.K28Z015.datum280.translatedRoot
    Elkies28.K28Z015.datum278.exponent Elkies28.K28Z015.datum279.exponent Elkies28.K28Z015.datum280.exponent
    Elkies28.K28Z015.datum278.root Elkies28.K28Z015.datum279.root Elkies28.K28Z015.datum280.root
    62695 62696 62697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum278 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum278 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum278 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum279 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum279 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum279 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum280 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum280 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum280 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144091) =
      [(62695, 2), (62696, 2), (62697, 2)])

/-- Fully split scalar CSR row 144092, above 785671. -/
theorem row_144092 : ordinaryPi (FullData.A.row (144092 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785671) := ⟨Elkies28.K28Z015.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144092 : Fin 149155) 785671
    Elkies28.K28Z015.datum282.translatedRoot Elkies28.K28Z015.datum283.translatedRoot Elkies28.K28Z015.datum284.translatedRoot
    Elkies28.K28Z015.datum282.exponent Elkies28.K28Z015.datum283.exponent Elkies28.K28Z015.datum284.exponent
    Elkies28.K28Z015.datum282.root Elkies28.K28Z015.datum283.root Elkies28.K28Z015.datum284.root
    62699 62700 62701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum282 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum282 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum282 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum283 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum283 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum283 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum284 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum284 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum284 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144092) =
      [(62699, 2), (62700, 2), (62701, 2)])

/-- Fully split scalar CSR row 144093, above 785717. -/
theorem row_144093 : ordinaryPi (FullData.A.row (144093 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785717) := ⟨Elkies28.K28Z015.datum285.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144093 : Fin 149155) 785717
    Elkies28.K28Z015.datum285.translatedRoot Elkies28.K28Z015.datum286.translatedRoot Elkies28.K28Z015.datum287.translatedRoot
    Elkies28.K28Z015.datum285.exponent Elkies28.K28Z015.datum286.exponent Elkies28.K28Z015.datum287.exponent
    Elkies28.K28Z015.datum285.root Elkies28.K28Z015.datum286.root Elkies28.K28Z015.datum287.root
    62702 62703 62704
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum285 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum285 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum285 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum286 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum286 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum286 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum287 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum287 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum287 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62704, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144093) =
      [(62702, 2), (62703, 2), (62704, 2)])

/-- Fully split scalar CSR row 144094, above 785737. -/
theorem row_144094 : ordinaryPi (FullData.A.row (144094 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785737) := ⟨Elkies28.K28Z015.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144094 : Fin 149155) 785737
    Elkies28.K28Z015.datum289.translatedRoot Elkies28.K28Z015.datum290.translatedRoot Elkies28.K28Z015.datum291.translatedRoot
    Elkies28.K28Z015.datum289.exponent Elkies28.K28Z015.datum290.exponent Elkies28.K28Z015.datum291.exponent
    Elkies28.K28Z015.datum289.root Elkies28.K28Z015.datum290.root Elkies28.K28Z015.datum291.root
    62706 62707 62708
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum289 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum289 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum289 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum290 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum290 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum290 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum291 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum291 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum291 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62708, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144094) =
      [(62706, 2), (62707, 2), (62708, 2)])

/-- Fully split scalar CSR row 144095, above 785773. -/
theorem row_144095 : ordinaryPi (FullData.A.row (144095 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785773) := ⟨Elkies28.K28Z015.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144095 : Fin 149155) 785773
    Elkies28.K28Z015.datum292.translatedRoot Elkies28.K28Z015.datum293.translatedRoot Elkies28.K28Z015.datum294.translatedRoot
    Elkies28.K28Z015.datum292.exponent Elkies28.K28Z015.datum293.exponent Elkies28.K28Z015.datum294.exponent
    Elkies28.K28Z015.datum292.root Elkies28.K28Z015.datum293.root Elkies28.K28Z015.datum294.root
    62709 62710 62711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum292 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum292 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum292 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum293 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum293 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum293 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum294 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum294 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum294 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144095) =
      [(62709, 2), (62710, 2), (62711, 2)])

/-- Fully split scalar CSR row 144096, above 785777. -/
theorem row_144096 : ordinaryPi (FullData.A.row (144096 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785777) := ⟨Elkies28.K28Z015.datum295.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144096 : Fin 149155) 785777
    Elkies28.K28Z015.datum295.translatedRoot Elkies28.K28Z015.datum296.translatedRoot Elkies28.K28Z015.datum297.translatedRoot
    Elkies28.K28Z015.datum295.exponent Elkies28.K28Z015.datum296.exponent Elkies28.K28Z015.datum297.exponent
    Elkies28.K28Z015.datum295.root Elkies28.K28Z015.datum296.root Elkies28.K28Z015.datum297.root
    62712 62713 62714
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum295 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum295 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum295 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum296 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum296 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum296 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum297 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum297 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum297 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62714, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144096) =
      [(62712, 2), (62713, 2), (62714, 2)])

/-- Fully split scalar CSR row 144097, above 785779. -/
theorem row_144097 : ordinaryPi (FullData.A.row (144097 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785779) := ⟨Elkies28.K28Z015.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144097 : Fin 149155) 785779
    Elkies28.K28Z015.datum298.translatedRoot Elkies28.K28Z015.datum299.translatedRoot Elkies28.K28Z015.datum300.translatedRoot
    Elkies28.K28Z015.datum298.exponent Elkies28.K28Z015.datum299.exponent Elkies28.K28Z015.datum300.exponent
    Elkies28.K28Z015.datum298.root Elkies28.K28Z015.datum299.root Elkies28.K28Z015.datum300.root
    62715 62716 62717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum298 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum298 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum298 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum299 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum299 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum299 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum300 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum300 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum300 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144097) =
      [(62715, 2), (62716, 2), (62717, 2)])

/-- Fully split scalar CSR row 144098, above 785803. -/
theorem row_144098 : ordinaryPi (FullData.A.row (144098 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785803) := ⟨Elkies28.K28Z015.datum302.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144098 : Fin 149155) 785803
    Elkies28.K28Z015.datum302.translatedRoot Elkies28.K28Z015.datum303.translatedRoot Elkies28.K28Z015.datum304.translatedRoot
    Elkies28.K28Z015.datum302.exponent Elkies28.K28Z015.datum303.exponent Elkies28.K28Z015.datum304.exponent
    Elkies28.K28Z015.datum302.root Elkies28.K28Z015.datum303.root Elkies28.K28Z015.datum304.root
    62719 62720 62721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum302 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum302 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum302 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum303 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum303 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum303 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum304 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum304 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum304 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144098) =
      [(62719, 2), (62720, 2), (62721, 2)])

/-- Fully split scalar CSR row 144099, above 785857. -/
theorem row_144099 : ordinaryPi (FullData.A.row (144099 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785857) := ⟨Elkies28.K28Z015.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144099 : Fin 149155) 785857
    Elkies28.K28Z015.datum306.translatedRoot Elkies28.K28Z015.datum307.translatedRoot Elkies28.K28Z015.datum308.translatedRoot
    Elkies28.K28Z015.datum306.exponent Elkies28.K28Z015.datum307.exponent Elkies28.K28Z015.datum308.exponent
    Elkies28.K28Z015.datum306.root Elkies28.K28Z015.datum307.root Elkies28.K28Z015.datum308.root
    62723 62724 62725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum306 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum306 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum306 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum307 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum307 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum307 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum308 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum308 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum308 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144099) =
      [(62723, 2), (62724, 2), (62725, 2)])

/-- Fully split scalar CSR row 144100, above 785921. -/
theorem row_144100 : ordinaryPi (FullData.A.row (144100 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785921) := ⟨Elkies28.K28Z015.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144100 : Fin 149155) 785921
    Elkies28.K28Z015.datum311.translatedRoot Elkies28.K28Z015.datum312.translatedRoot Elkies28.K28Z015.datum313.translatedRoot
    Elkies28.K28Z015.datum311.exponent Elkies28.K28Z015.datum312.exponent Elkies28.K28Z015.datum313.exponent
    Elkies28.K28Z015.datum311.root Elkies28.K28Z015.datum312.root Elkies28.K28Z015.datum313.root
    62728 62729 62730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum311 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum311 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum311 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum312 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum312 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum312 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum313 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum313 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum313 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144100) =
      [(62728, 2), (62729, 2), (62730, 2)])

/-- Fully split scalar CSR row 144101, above 785947. -/
theorem row_144101 : ordinaryPi (FullData.A.row (144101 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 785947) := ⟨Elkies28.K28Z015.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144101 : Fin 149155) 785947
    Elkies28.K28Z015.datum314.translatedRoot Elkies28.K28Z015.datum315.translatedRoot Elkies28.K28Z015.datum316.translatedRoot
    Elkies28.K28Z015.datum314.exponent Elkies28.K28Z015.datum315.exponent Elkies28.K28Z015.datum316.exponent
    Elkies28.K28Z015.datum314.root Elkies28.K28Z015.datum315.root Elkies28.K28Z015.datum316.root
    62731 62732 62733
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum314 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum314 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum314 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum315 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum315 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum315 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum316 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum316 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum316 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62733, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144101) =
      [(62731, 2), (62732, 2), (62733, 2)])

/-- Fully split scalar CSR row 144102, above 786017. -/
theorem row_144102 : ordinaryPi (FullData.A.row (144102 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 786017) := ⟨Elkies28.K28Z015.datum319.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144102 : Fin 149155) 786017
    Elkies28.K28Z015.datum319.translatedRoot Elkies28.K28Z015.datum320.translatedRoot Elkies28.K28Z015.datum321.translatedRoot
    Elkies28.K28Z015.datum319.exponent Elkies28.K28Z015.datum320.exponent Elkies28.K28Z015.datum321.exponent
    Elkies28.K28Z015.datum319.root Elkies28.K28Z015.datum320.root Elkies28.K28Z015.datum321.root
    62736 62737 62738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum319 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum319 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum319 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum320 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum320 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum320 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum321 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum321 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum321 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144102) =
      [(62736, 2), (62737, 2), (62738, 2)])

/-- Fully split scalar CSR row 144103, above 786077. -/
theorem row_144103 : ordinaryPi (FullData.A.row (144103 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 786077) := ⟨Elkies28.K28Z015.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144103 : Fin 149155) 786077
    Elkies28.K28Z015.datum325.translatedRoot Elkies28.K28Z015.datum326.translatedRoot Elkies28.K28Z015.datum327.translatedRoot
    Elkies28.K28Z015.datum325.exponent Elkies28.K28Z015.datum326.exponent Elkies28.K28Z015.datum327.exponent
    Elkies28.K28Z015.datum325.root Elkies28.K28Z015.datum326.root Elkies28.K28Z015.datum327.root
    62742 62743 62744
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum325 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum325 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum325 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum326 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum326 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum326 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum327 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum327 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum327 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62744, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144103) =
      [(62742, 2), (62743, 2), (62744, 2)])

/-- Fully split scalar CSR row 144104, above 786109. -/
theorem row_144104 : ordinaryPi (FullData.A.row (144104 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 786109) := ⟨Elkies28.K28Z015.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144104 : Fin 149155) 786109
    Elkies28.K28Z015.datum328.translatedRoot Elkies28.K28Z015.datum329.translatedRoot Elkies28.K28Z015.datum330.translatedRoot
    Elkies28.K28Z015.datum328.exponent Elkies28.K28Z015.datum329.exponent Elkies28.K28Z015.datum330.exponent
    Elkies28.K28Z015.datum328.root Elkies28.K28Z015.datum329.root Elkies28.K28Z015.datum330.root
    62745 62746 62747
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum328 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum328 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum328 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum329 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum329 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum329 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum330 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum330 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum330 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62747, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144104) =
      [(62745, 2), (62746, 2), (62747, 2)])

/-- Fully split scalar CSR row 144105, above 786151. -/
theorem row_144105 : ordinaryPi (FullData.A.row (144105 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 786151) := ⟨Elkies28.K28Z015.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144105 : Fin 149155) 786151
    Elkies28.K28Z015.datum331.translatedRoot Elkies28.K28Z015.datum332.translatedRoot Elkies28.K28Z015.datum333.translatedRoot
    Elkies28.K28Z015.datum331.exponent Elkies28.K28Z015.datum332.exponent Elkies28.K28Z015.datum333.exponent
    Elkies28.K28Z015.datum331.root Elkies28.K28Z015.datum332.root Elkies28.K28Z015.datum333.root
    62748 62749 62750
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum331 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum331 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum331 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum332 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum332 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum332 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum333 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum333 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum333 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62750, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144105) =
      [(62748, 2), (62749, 2), (62750, 2)])

/-- Fully split scalar CSR row 144106, above 786197. -/
theorem row_144106 : ordinaryPi (FullData.A.row (144106 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 786197) := ⟨Elkies28.K28Z015.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144106 : Fin 149155) 786197
    Elkies28.K28Z015.datum336.translatedRoot Elkies28.K28Z015.datum337.translatedRoot Elkies28.K28Z015.datum338.translatedRoot
    Elkies28.K28Z015.datum336.exponent Elkies28.K28Z015.datum337.exponent Elkies28.K28Z015.datum338.exponent
    Elkies28.K28Z015.datum336.root Elkies28.K28Z015.datum337.root Elkies28.K28Z015.datum338.root
    62753 62754 62755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum336 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum336 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum336 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum337 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum337 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum337 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum338 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum338 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum338 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144106) =
      [(62753, 2), (62754, 2), (62755, 2)])

/-- Fully split scalar CSR row 144107, above 786419. -/
theorem row_144107 : ordinaryPi (FullData.A.row (144107 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 786419) := ⟨Elkies28.K28Z015.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144107 : Fin 149155) 786419
    Elkies28.K28Z015.datum347.translatedRoot Elkies28.K28Z015.datum348.translatedRoot Elkies28.K28Z015.datum349.translatedRoot
    Elkies28.K28Z015.datum347.exponent Elkies28.K28Z015.datum348.exponent Elkies28.K28Z015.datum349.exponent
    Elkies28.K28Z015.datum347.root Elkies28.K28Z015.datum348.root Elkies28.K28Z015.datum349.root
    62764 62765 62766
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum347 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum347 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum347 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum348 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum348 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum348 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum349 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum349 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum349 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62766, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144107) =
      [(62764, 2), (62765, 2), (62766, 2)])

/-- Fully split scalar CSR row 144108, above 786433. -/
theorem row_144108 : ordinaryPi (FullData.A.row (144108 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 786433) := ⟨Elkies28.K28Z015.datum351.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144108 : Fin 149155) 786433
    Elkies28.K28Z015.datum351.translatedRoot Elkies28.K28Z015.datum352.translatedRoot Elkies28.K28Z015.datum353.translatedRoot
    Elkies28.K28Z015.datum351.exponent Elkies28.K28Z015.datum352.exponent Elkies28.K28Z015.datum353.exponent
    Elkies28.K28Z015.datum351.root Elkies28.K28Z015.datum352.root Elkies28.K28Z015.datum353.root
    62768 62769 62770
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum351 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum351 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum351 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum352 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum352 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum352 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum353 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum353 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum353 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62770, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144108) =
      [(62768, 2), (62769, 2), (62770, 2)])

/-- Fully split scalar CSR row 144109, above 786469. -/
theorem row_144109 : ordinaryPi (FullData.A.row (144109 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 786469) := ⟨Elkies28.K28Z015.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144109 : Fin 149155) 786469
    Elkies28.K28Z015.datum354.translatedRoot Elkies28.K28Z015.datum355.translatedRoot Elkies28.K28Z015.datum356.translatedRoot
    Elkies28.K28Z015.datum354.exponent Elkies28.K28Z015.datum355.exponent Elkies28.K28Z015.datum356.exponent
    Elkies28.K28Z015.datum354.root Elkies28.K28Z015.datum355.root Elkies28.K28Z015.datum356.root
    62771 62772 62773
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum354 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum354 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum354 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum355 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum355 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum355 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum356 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum356 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum356 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62773, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144109) =
      [(62771, 2), (62772, 2), (62773, 2)])

/-- Fully split scalar CSR row 144110, above 786691. -/
theorem row_144110 : ordinaryPi (FullData.A.row (144110 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 786691) := ⟨Elkies28.K28Z015.datum365.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144110 : Fin 149155) 786691
    Elkies28.K28Z015.datum365.translatedRoot Elkies28.K28Z015.datum366.translatedRoot Elkies28.K28Z015.datum367.translatedRoot
    Elkies28.K28Z015.datum365.exponent Elkies28.K28Z015.datum366.exponent Elkies28.K28Z015.datum367.exponent
    Elkies28.K28Z015.datum365.root Elkies28.K28Z015.datum366.root Elkies28.K28Z015.datum367.root
    62782 62783 62784
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum365 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum365 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum365 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum366 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum366 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum366 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum367 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum367 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum367 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62784, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144110) =
      [(62782, 2), (62783, 2), (62784, 2)])

/-- Fully split scalar CSR row 144111, above 786707. -/
theorem row_144111 : ordinaryPi (FullData.A.row (144111 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 786707) := ⟨Elkies28.K28Z015.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144111 : Fin 149155) 786707
    Elkies28.K28Z015.datum370.translatedRoot Elkies28.K28Z015.datum371.translatedRoot Elkies28.K28Z015.datum372.translatedRoot
    Elkies28.K28Z015.datum370.exponent Elkies28.K28Z015.datum371.exponent Elkies28.K28Z015.datum372.exponent
    Elkies28.K28Z015.datum370.root Elkies28.K28Z015.datum371.root Elkies28.K28Z015.datum372.root
    62787 62788 62789
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum370 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum370 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum370 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum371 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum371 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum371 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum372 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum372 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum372 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62789, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144111) =
      [(62787, 2), (62788, 2), (62789, 2)])

/-- Fully split scalar CSR row 144112, above 786803. -/
theorem row_144112 : ordinaryPi (FullData.A.row (144112 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 786803) := ⟨Elkies28.K28Z015.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144112 : Fin 149155) 786803
    Elkies28.K28Z015.datum374.translatedRoot Elkies28.K28Z015.datum375.translatedRoot Elkies28.K28Z015.datum376.translatedRoot
    Elkies28.K28Z015.datum374.exponent Elkies28.K28Z015.datum375.exponent Elkies28.K28Z015.datum376.exponent
    Elkies28.K28Z015.datum374.root Elkies28.K28Z015.datum375.root Elkies28.K28Z015.datum376.root
    62791 62792 62793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum374 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum374 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum374 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum375 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum375 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum375 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum376 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum376 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum376 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144112) =
      [(62791, 2), (62792, 2), (62793, 2)])

/-- Fully split scalar CSR row 144113, above 786881. -/
theorem row_144113 : ordinaryPi (FullData.A.row (144113 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 786881) := ⟨Elkies28.K28Z015.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144113 : Fin 149155) 786881
    Elkies28.K28Z015.datum379.translatedRoot Elkies28.K28Z015.datum380.translatedRoot Elkies28.K28Z015.datum381.translatedRoot
    Elkies28.K28Z015.datum379.exponent Elkies28.K28Z015.datum380.exponent Elkies28.K28Z015.datum381.exponent
    Elkies28.K28Z015.datum379.root Elkies28.K28Z015.datum380.root Elkies28.K28Z015.datum381.root
    62796 62797 62798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum379 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum379 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum379 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum380 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum380 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum380 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum381 ∈ Elkies28.K28C313.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum381 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum381 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144113) =
      [(62796, 2), (62797, 2), (62798, 2)])

/-- Fully split scalar CSR row 144114, above 787217. -/
theorem row_144114 : ordinaryPi (FullData.A.row (144114 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 787217) := ⟨Elkies28.K28Z015.datum400.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144114 : Fin 149155) 787217
    Elkies28.K28Z015.datum400.translatedRoot Elkies28.K28Z015.datum401.translatedRoot Elkies28.K28Z015.datum402.translatedRoot
    Elkies28.K28Z015.datum400.exponent Elkies28.K28Z015.datum401.exponent Elkies28.K28Z015.datum402.exponent
    Elkies28.K28Z015.datum400.root Elkies28.K28Z015.datum401.root Elkies28.K28Z015.datum402.root
    62817 62818 62819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum400 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum400 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum400 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum401 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum401 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum401 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum402 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum402 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum402 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144114) =
      [(62817, 2), (62818, 2), (62819, 2)])

/-- Fully split scalar CSR row 144115, above 787331. -/
theorem row_144115 : ordinaryPi (FullData.A.row (144115 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 787331) := ⟨Elkies28.K28Z015.datum406.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144115 : Fin 149155) 787331
    Elkies28.K28Z015.datum406.translatedRoot Elkies28.K28Z015.datum407.translatedRoot Elkies28.K28Z015.datum408.translatedRoot
    Elkies28.K28Z015.datum406.exponent Elkies28.K28Z015.datum407.exponent Elkies28.K28Z015.datum408.exponent
    Elkies28.K28Z015.datum406.root Elkies28.K28Z015.datum407.root Elkies28.K28Z015.datum408.root
    62823 62824 62825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum406 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum406 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum406 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum407 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum407 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum407 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum408 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum408 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum408 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144115) =
      [(62823, 2), (62824, 2), (62825, 2)])

/-- Fully split scalar CSR row 144116, above 787357. -/
theorem row_144116 : ordinaryPi (FullData.A.row (144116 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 787357) := ⟨Elkies28.K28Z015.datum410.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144116 : Fin 149155) 787357
    Elkies28.K28Z015.datum410.translatedRoot Elkies28.K28Z015.datum411.translatedRoot Elkies28.K28Z015.datum412.translatedRoot
    Elkies28.K28Z015.datum410.exponent Elkies28.K28Z015.datum411.exponent Elkies28.K28Z015.datum412.exponent
    Elkies28.K28Z015.datum410.root Elkies28.K28Z015.datum411.root Elkies28.K28Z015.datum412.root
    62827 62828 62829
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum410 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum410 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum410 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum411 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum411 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum411 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum412 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum412 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum412 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62829, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144116) =
      [(62827, 2), (62828, 2), (62829, 2)])

/-- Fully split scalar CSR row 144117, above 787439. -/
theorem row_144117 : ordinaryPi (FullData.A.row (144117 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 787439) := ⟨Elkies28.K28Z015.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144117 : Fin 149155) 787439
    Elkies28.K28Z015.datum415.translatedRoot Elkies28.K28Z015.datum416.translatedRoot Elkies28.K28Z015.datum417.translatedRoot
    Elkies28.K28Z015.datum415.exponent Elkies28.K28Z015.datum416.exponent Elkies28.K28Z015.datum417.exponent
    Elkies28.K28Z015.datum415.root Elkies28.K28Z015.datum416.root Elkies28.K28Z015.datum417.root
    62832 62833 62834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum415 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum415 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum415 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum416 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum416 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum416 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum417 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum417 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum417 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144117) =
      [(62832, 2), (62833, 2), (62834, 2)])

/-- Fully split scalar CSR row 144118, above 787573. -/
theorem row_144118 : ordinaryPi (FullData.A.row (144118 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 787573) := ⟨Elkies28.K28Z015.datum423.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144118 : Fin 149155) 787573
    Elkies28.K28Z015.datum423.translatedRoot Elkies28.K28Z015.datum424.translatedRoot Elkies28.K28Z015.datum425.translatedRoot
    Elkies28.K28Z015.datum423.exponent Elkies28.K28Z015.datum424.exponent Elkies28.K28Z015.datum425.exponent
    Elkies28.K28Z015.datum423.root Elkies28.K28Z015.datum424.root Elkies28.K28Z015.datum425.root
    62840 62841 62842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum423 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum423 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum423 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum424 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum424 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum424 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum425 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum425 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum425 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144118) =
      [(62840, 2), (62841, 2), (62842, 2)])

/-- Fully split scalar CSR row 144119, above 787771. -/
theorem row_144119 : ordinaryPi (FullData.A.row (144119 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 787771) := ⟨Elkies28.K28Z015.datum434.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144119 : Fin 149155) 787771
    Elkies28.K28Z015.datum434.translatedRoot Elkies28.K28Z015.datum435.translatedRoot Elkies28.K28Z015.datum436.translatedRoot
    Elkies28.K28Z015.datum434.exponent Elkies28.K28Z015.datum435.exponent Elkies28.K28Z015.datum436.exponent
    Elkies28.K28Z015.datum434.root Elkies28.K28Z015.datum435.root Elkies28.K28Z015.datum436.root
    62851 62852 62853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum434 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum434 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum434 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum435 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum435 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum435 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum436 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum436 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum436 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144119) =
      [(62851, 2), (62852, 2), (62853, 2)])

/-- Fully split scalar CSR row 144120, above 787907. -/
theorem row_144120 : ordinaryPi (FullData.A.row (144120 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 787907) := ⟨Elkies28.K28Z015.datum443.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144120 : Fin 149155) 787907
    Elkies28.K28Z015.datum443.translatedRoot Elkies28.K28Z015.datum444.translatedRoot Elkies28.K28Z015.datum445.translatedRoot
    Elkies28.K28Z015.datum443.exponent Elkies28.K28Z015.datum444.exponent Elkies28.K28Z015.datum445.exponent
    Elkies28.K28Z015.datum443.root Elkies28.K28Z015.datum444.root Elkies28.K28Z015.datum445.root
    62860 62861 62862
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum443 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum443 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum443 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum444 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum444 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum444 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum445 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum445 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum445 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62862, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144120) =
      [(62860, 2), (62861, 2), (62862, 2)])

/-- Fully split scalar CSR row 144121, above 788023. -/
theorem row_144121 : ordinaryPi (FullData.A.row (144121 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 788023) := ⟨Elkies28.K28Z015.datum448.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144121 : Fin 149155) 788023
    Elkies28.K28Z015.datum448.translatedRoot Elkies28.K28Z015.datum449.translatedRoot Elkies28.K28Z015.datum450.translatedRoot
    Elkies28.K28Z015.datum448.exponent Elkies28.K28Z015.datum449.exponent Elkies28.K28Z015.datum450.exponent
    Elkies28.K28Z015.datum448.root Elkies28.K28Z015.datum449.root Elkies28.K28Z015.datum450.root
    62865 62866 62867
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum448 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum448 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum448 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum449 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum449 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum449 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum450 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum450 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum450 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62867, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144121) =
      [(62865, 2), (62866, 2), (62867, 2)])

/-- Fully split scalar CSR row 144122, above 788213. -/
theorem row_144122 : ordinaryPi (FullData.A.row (144122 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 788213) := ⟨Elkies28.K28Z015.datum461.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144122 : Fin 149155) 788213
    Elkies28.K28Z015.datum461.translatedRoot Elkies28.K28Z015.datum462.translatedRoot Elkies28.K28Z015.datum463.translatedRoot
    Elkies28.K28Z015.datum461.exponent Elkies28.K28Z015.datum462.exponent Elkies28.K28Z015.datum463.exponent
    Elkies28.K28Z015.datum461.root Elkies28.K28Z015.datum462.root Elkies28.K28Z015.datum463.root
    62878 62879 62880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum461 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum461 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum461 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum462 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum462 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum462 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum463 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum463 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum463 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144122) =
      [(62878, 2), (62879, 2), (62880, 2)])

/-- Fully split scalar CSR row 144123, above 788369. -/
theorem row_144123 : ordinaryPi (FullData.A.row (144123 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 788369) := ⟨Elkies28.K28Z015.datum472.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144123 : Fin 149155) 788369
    Elkies28.K28Z015.datum472.translatedRoot Elkies28.K28Z015.datum473.translatedRoot Elkies28.K28Z015.datum474.translatedRoot
    Elkies28.K28Z015.datum472.exponent Elkies28.K28Z015.datum473.exponent Elkies28.K28Z015.datum474.exponent
    Elkies28.K28Z015.datum472.root Elkies28.K28Z015.datum473.root Elkies28.K28Z015.datum474.root
    62889 62890 62891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum472 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum472 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum472 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum473 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum473 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum473 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum474 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum474 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum474 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144123) =
      [(62889, 2), (62890, 2), (62891, 2)])

/-- Fully split scalar CSR row 144124, above 788537. -/
theorem row_144124 : ordinaryPi (FullData.A.row (144124 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 788537) := ⟨Elkies28.K28Z015.datum485.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144124 : Fin 149155) 788537
    Elkies28.K28Z015.datum485.translatedRoot Elkies28.K28Z015.datum486.translatedRoot Elkies28.K28Z015.datum487.translatedRoot
    Elkies28.K28Z015.datum485.exponent Elkies28.K28Z015.datum486.exponent Elkies28.K28Z015.datum487.exponent
    Elkies28.K28Z015.datum485.root Elkies28.K28Z015.datum486.root Elkies28.K28Z015.datum487.root
    62902 62903 62904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum485 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum485 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum485 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum486 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum486 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum486 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum487 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum487 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum487 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144124) =
      [(62902, 2), (62903, 2), (62904, 2)])

/-- Fully split scalar CSR row 144125, above 788621. -/
theorem row_144125 : ordinaryPi (FullData.A.row (144125 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 788621) := ⟨Elkies28.K28Z015.datum491.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144125 : Fin 149155) 788621
    Elkies28.K28Z015.datum491.translatedRoot Elkies28.K28Z015.datum492.translatedRoot Elkies28.K28Z015.datum493.translatedRoot
    Elkies28.K28Z015.datum491.exponent Elkies28.K28Z015.datum492.exponent Elkies28.K28Z015.datum493.exponent
    Elkies28.K28Z015.datum491.root Elkies28.K28Z015.datum492.root Elkies28.K28Z015.datum493.root
    62908 62909 62910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum491 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum491 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum491 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum492 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum492 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum492 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum493 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum493 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum493 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144125) =
      [(62908, 2), (62909, 2), (62910, 2)])

/-- Fully split scalar CSR row 144126, above 788873. -/
theorem row_144126 : ordinaryPi (FullData.A.row (144126 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 788873) := ⟨Elkies28.K28Z015.datum504.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144126 : Fin 149155) 788873
    Elkies28.K28Z015.datum504.translatedRoot Elkies28.K28Z015.datum505.translatedRoot Elkies28.K28Z015.datum506.translatedRoot
    Elkies28.K28Z015.datum504.exponent Elkies28.K28Z015.datum505.exponent Elkies28.K28Z015.datum506.exponent
    Elkies28.K28Z015.datum504.root Elkies28.K28Z015.datum505.root Elkies28.K28Z015.datum506.root
    62921 62922 62923
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum504 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum504 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum504 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum505 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum505 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum505 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum506 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum506 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum506 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62923, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144126) =
      [(62921, 2), (62922, 2), (62923, 2)])

/-- Fully split scalar CSR row 144127, above 788897. -/
theorem row_144127 : ordinaryPi (FullData.A.row (144127 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 788897) := ⟨Elkies28.K28Z015.datum507.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144127 : Fin 149155) 788897
    Elkies28.K28Z015.datum507.translatedRoot Elkies28.K28Z015.datum508.translatedRoot Elkies28.K28Z015.datum509.translatedRoot
    Elkies28.K28Z015.datum507.exponent Elkies28.K28Z015.datum508.exponent Elkies28.K28Z015.datum509.exponent
    Elkies28.K28Z015.datum507.root Elkies28.K28Z015.datum508.root Elkies28.K28Z015.datum509.root
    62924 62925 62926
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum507 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum507 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum507 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum508 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum508 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum508 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum509 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum509 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum509 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62926, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144127) =
      [(62924, 2), (62925, 2), (62926, 2)])

/-- Fully split scalar CSR row 144128, above 788941. -/
theorem row_144128 : ordinaryPi (FullData.A.row (144128 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 788941) := ⟨Elkies28.K28Z015.datum513.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144128 : Fin 149155) 788941
    Elkies28.K28Z015.datum513.translatedRoot Elkies28.K28Z015.datum514.translatedRoot Elkies28.K28Z015.datum515.translatedRoot
    Elkies28.K28Z015.datum513.exponent Elkies28.K28Z015.datum514.exponent Elkies28.K28Z015.datum515.exponent
    Elkies28.K28Z015.datum513.root Elkies28.K28Z015.datum514.root Elkies28.K28Z015.datum515.root
    62930 62931 62932
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum513 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum513 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum513 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum514 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum514 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum514 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum515 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum515 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum515 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62932, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144128) =
      [(62930, 2), (62931, 2), (62932, 2)])

/-- Fully split scalar CSR row 144129, above 789001. -/
theorem row_144129 : ordinaryPi (FullData.A.row (144129 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789001) := ⟨Elkies28.K28Z015.datum521.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144129 : Fin 149155) 789001
    Elkies28.K28Z015.datum521.translatedRoot Elkies28.K28Z015.datum522.translatedRoot Elkies28.K28Z015.datum523.translatedRoot
    Elkies28.K28Z015.datum521.exponent Elkies28.K28Z015.datum522.exponent Elkies28.K28Z015.datum523.exponent
    Elkies28.K28Z015.datum521.root Elkies28.K28Z015.datum522.root Elkies28.K28Z015.datum523.root
    62938 62939 62940
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum521 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum521 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum521 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum522 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum522 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum522 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum523 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum523 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum523 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62940, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144129) =
      [(62938, 2), (62939, 2), (62940, 2)])

/-- Fully split scalar CSR row 144130, above 789067. -/
theorem row_144130 : ordinaryPi (FullData.A.row (144130 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789067) := ⟨Elkies28.K28Z015.datum526.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144130 : Fin 149155) 789067
    Elkies28.K28Z015.datum526.translatedRoot Elkies28.K28Z015.datum527.translatedRoot Elkies28.K28Z015.datum528.translatedRoot
    Elkies28.K28Z015.datum526.exponent Elkies28.K28Z015.datum527.exponent Elkies28.K28Z015.datum528.exponent
    Elkies28.K28Z015.datum526.root Elkies28.K28Z015.datum527.root Elkies28.K28Z015.datum528.root
    62943 62944 62945
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum526 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum526 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum526 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum527 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum527 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum527 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum528 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum528 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum528 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62945, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144130) =
      [(62943, 2), (62944, 2), (62945, 2)])

/-- Fully split scalar CSR row 144131, above 789077. -/
theorem row_144131 : ordinaryPi (FullData.A.row (144131 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789077) := ⟨Elkies28.K28Z015.datum529.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144131 : Fin 149155) 789077
    Elkies28.K28Z015.datum529.translatedRoot Elkies28.K28Z015.datum530.translatedRoot Elkies28.K28Z015.datum531.translatedRoot
    Elkies28.K28Z015.datum529.exponent Elkies28.K28Z015.datum530.exponent Elkies28.K28Z015.datum531.exponent
    Elkies28.K28Z015.datum529.root Elkies28.K28Z015.datum530.root Elkies28.K28Z015.datum531.root
    62946 62947 62948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum529 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum529 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum529 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum530 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum530 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum530 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum531 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum531 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum531 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144131) =
      [(62946, 2), (62947, 2), (62948, 2)])

/-- Fully split scalar CSR row 144132, above 789091. -/
theorem row_144132 : ordinaryPi (FullData.A.row (144132 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789091) := ⟨Elkies28.K28Z015.datum532.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144132 : Fin 149155) 789091
    Elkies28.K28Z015.datum532.translatedRoot Elkies28.K28Z015.datum533.translatedRoot Elkies28.K28Z015.datum534.translatedRoot
    Elkies28.K28Z015.datum532.exponent Elkies28.K28Z015.datum533.exponent Elkies28.K28Z015.datum534.exponent
    Elkies28.K28Z015.datum532.root Elkies28.K28Z015.datum533.root Elkies28.K28Z015.datum534.root
    62949 62950 62951
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum532 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum532 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum532 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum533 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum533 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum533 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum534 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum534 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum534 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62951, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144132) =
      [(62949, 2), (62950, 2), (62951, 2)])

/-- Fully split scalar CSR row 144133, above 789109. -/
theorem row_144133 : ordinaryPi (FullData.A.row (144133 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789109) := ⟨Elkies28.K28Z015.datum536.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144133 : Fin 149155) 789109
    Elkies28.K28Z015.datum536.translatedRoot Elkies28.K28Z015.datum537.translatedRoot Elkies28.K28Z015.datum538.translatedRoot
    Elkies28.K28Z015.datum536.exponent Elkies28.K28Z015.datum537.exponent Elkies28.K28Z015.datum538.exponent
    Elkies28.K28Z015.datum536.root Elkies28.K28Z015.datum537.root Elkies28.K28Z015.datum538.root
    62953 62954 62955
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum536 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum536 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum536 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum537 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum537 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum537 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum538 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum538 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum538 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62955, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144133) =
      [(62953, 2), (62954, 2), (62955, 2)])

/-- Fully split scalar CSR row 144134, above 789149. -/
theorem row_144134 : ordinaryPi (FullData.A.row (144134 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789149) := ⟨Elkies28.K28Z015.datum540.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144134 : Fin 149155) 789149
    Elkies28.K28Z015.datum540.translatedRoot Elkies28.K28Z015.datum541.translatedRoot Elkies28.K28Z015.datum542.translatedRoot
    Elkies28.K28Z015.datum540.exponent Elkies28.K28Z015.datum541.exponent Elkies28.K28Z015.datum542.exponent
    Elkies28.K28Z015.datum540.root Elkies28.K28Z015.datum541.root Elkies28.K28Z015.datum542.root
    62957 62958 62959
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum540 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum540 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum540 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum541 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum541 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum541 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum542 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum542 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum542 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62959, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144134) =
      [(62957, 2), (62958, 2), (62959, 2)])

/-- Fully split scalar CSR row 144135, above 789227. -/
theorem row_144135 : ordinaryPi (FullData.A.row (144135 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789227) := ⟨Elkies28.K28Z015.datum545.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144135 : Fin 149155) 789227
    Elkies28.K28Z015.datum545.translatedRoot Elkies28.K28Z015.datum546.translatedRoot Elkies28.K28Z015.datum547.translatedRoot
    Elkies28.K28Z015.datum545.exponent Elkies28.K28Z015.datum546.exponent Elkies28.K28Z015.datum547.exponent
    Elkies28.K28Z015.datum545.root Elkies28.K28Z015.datum546.root Elkies28.K28Z015.datum547.root
    62962 62963 62964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum545 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum545 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum545 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum546 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum546 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum546 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum547 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum547 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum547 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144135) =
      [(62962, 2), (62963, 2), (62964, 2)])

/-- Fully split scalar CSR row 144136, above 789331. -/
theorem row_144136 : ordinaryPi (FullData.A.row (144136 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789331) := ⟨Elkies28.K28Z015.datum551.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144136 : Fin 149155) 789331
    Elkies28.K28Z015.datum551.translatedRoot Elkies28.K28Z015.datum552.translatedRoot Elkies28.K28Z015.datum553.translatedRoot
    Elkies28.K28Z015.datum551.exponent Elkies28.K28Z015.datum552.exponent Elkies28.K28Z015.datum553.exponent
    Elkies28.K28Z015.datum551.root Elkies28.K28Z015.datum552.root Elkies28.K28Z015.datum553.root
    62968 62969 62970
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum551 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum551 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum551 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum552 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum552 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum552 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum553 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum553 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum553 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62970, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144136) =
      [(62968, 2), (62969, 2), (62970, 2)])

/-- Fully split scalar CSR row 144137, above 789377. -/
theorem row_144137 : ordinaryPi (FullData.A.row (144137 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789377) := ⟨Elkies28.K28Z015.datum556.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144137 : Fin 149155) 789377
    Elkies28.K28Z015.datum556.translatedRoot Elkies28.K28Z015.datum557.translatedRoot Elkies28.K28Z015.datum558.translatedRoot
    Elkies28.K28Z015.datum556.exponent Elkies28.K28Z015.datum557.exponent Elkies28.K28Z015.datum558.exponent
    Elkies28.K28Z015.datum556.root Elkies28.K28Z015.datum557.root Elkies28.K28Z015.datum558.root
    62973 62974 62975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum556 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum556 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum556 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum557 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum557 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum557 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum558 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum558 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum558 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144137) =
      [(62973, 2), (62974, 2), (62975, 2)])

/-- Fully split scalar CSR row 144138, above 789389. -/
theorem row_144138 : ordinaryPi (FullData.A.row (144138 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789389) := ⟨Elkies28.K28Z015.datum559.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144138 : Fin 149155) 789389
    Elkies28.K28Z015.datum559.translatedRoot Elkies28.K28Z015.datum560.translatedRoot Elkies28.K28Z015.datum561.translatedRoot
    Elkies28.K28Z015.datum559.exponent Elkies28.K28Z015.datum560.exponent Elkies28.K28Z015.datum561.exponent
    Elkies28.K28Z015.datum559.root Elkies28.K28Z015.datum560.root Elkies28.K28Z015.datum561.root
    62976 62977 62978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum559 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum559 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum559 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum560 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum560 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum560 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum561 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum561 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum561 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144138) =
      [(62976, 2), (62977, 2), (62978, 2)])

/-- Fully split scalar CSR row 144139, above 789391. -/
theorem row_144139 : ordinaryPi (FullData.A.row (144139 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789391) := ⟨Elkies28.K28Z015.datum562.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144139 : Fin 149155) 789391
    Elkies28.K28Z015.datum562.translatedRoot Elkies28.K28Z015.datum563.translatedRoot Elkies28.K28Z015.datum564.translatedRoot
    Elkies28.K28Z015.datum562.exponent Elkies28.K28Z015.datum563.exponent Elkies28.K28Z015.datum564.exponent
    Elkies28.K28Z015.datum562.root Elkies28.K28Z015.datum563.root Elkies28.K28Z015.datum564.root
    62979 62980 62981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum562 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum562 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum562 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum563 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum563 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum563 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum564 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum564 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum564 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144139) =
      [(62979, 2), (62980, 2), (62981, 2)])

/-- Fully split scalar CSR row 144140, above 789493. -/
theorem row_144140 : ordinaryPi (FullData.A.row (144140 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789493) := ⟨Elkies28.K28Z015.datum567.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144140 : Fin 149155) 789493
    Elkies28.K28Z015.datum567.translatedRoot Elkies28.K28Z015.datum568.translatedRoot Elkies28.K28Z015.datum569.translatedRoot
    Elkies28.K28Z015.datum567.exponent Elkies28.K28Z015.datum568.exponent Elkies28.K28Z015.datum569.exponent
    Elkies28.K28Z015.datum567.root Elkies28.K28Z015.datum568.root Elkies28.K28Z015.datum569.root
    62984 62985 62986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum567 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum567 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum567 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum568 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum568 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum568 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum569 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum569 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum569 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144140) =
      [(62984, 2), (62985, 2), (62986, 2)])

/-- Fully split scalar CSR row 144141, above 789557. -/
theorem row_144141 : ordinaryPi (FullData.A.row (144141 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789557) := ⟨Elkies28.K28Z015.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144141 : Fin 149155) 789557
    Elkies28.K28Z015.datum571.translatedRoot Elkies28.K28Z015.datum572.translatedRoot Elkies28.K28Z015.datum573.translatedRoot
    Elkies28.K28Z015.datum571.exponent Elkies28.K28Z015.datum572.exponent Elkies28.K28Z015.datum573.exponent
    Elkies28.K28Z015.datum571.root Elkies28.K28Z015.datum572.root Elkies28.K28Z015.datum573.root
    62988 62989 62990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum571 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum571 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum571 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum572 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum572 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum572 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum573 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum573 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum573 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144141) =
      [(62988, 2), (62989, 2), (62990, 2)])

/-- Fully split scalar CSR row 144142, above 789623. -/
theorem row_144142 : ordinaryPi (FullData.A.row (144142 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789623) := ⟨Elkies28.K28Z015.datum578.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144142 : Fin 149155) 789623
    Elkies28.K28Z015.datum578.translatedRoot Elkies28.K28Z015.datum579.translatedRoot Elkies28.K28Z015.datum580.translatedRoot
    Elkies28.K28Z015.datum578.exponent Elkies28.K28Z015.datum579.exponent Elkies28.K28Z015.datum580.exponent
    Elkies28.K28Z015.datum578.root Elkies28.K28Z015.datum579.root Elkies28.K28Z015.datum580.root
    62995 62996 62997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum578 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum578 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum578 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum579 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum579 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum579 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum580 ∈ Elkies28.K28C314.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum580 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum580 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨62997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144142) =
      [(62995, 2), (62996, 2), (62997, 2)])

/-- Fully split scalar CSR row 144143, above 789829. -/
theorem row_144143 : ordinaryPi (FullData.A.row (144143 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789829) := ⟨Elkies28.K28Z015.datum588.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144143 : Fin 149155) 789829
    Elkies28.K28Z015.datum588.translatedRoot Elkies28.K28Z015.datum589.translatedRoot Elkies28.K28Z015.datum590.translatedRoot
    Elkies28.K28Z015.datum588.exponent Elkies28.K28Z015.datum589.exponent Elkies28.K28Z015.datum590.exponent
    Elkies28.K28Z015.datum588.root Elkies28.K28Z015.datum589.root Elkies28.K28Z015.datum590.root
    63005 63006 63007
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum588 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum588 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum588 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum589 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum589 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum589 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum590 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum590 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum590 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63007, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144143) =
      [(63005, 2), (63006, 2), (63007, 2)])

/-- Fully split scalar CSR row 144144, above 789941. -/
theorem row_144144 : ordinaryPi (FullData.A.row (144144 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789941) := ⟨Elkies28.K28Z015.datum594.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144144 : Fin 149155) 789941
    Elkies28.K28Z015.datum594.translatedRoot Elkies28.K28Z015.datum595.translatedRoot Elkies28.K28Z015.datum596.translatedRoot
    Elkies28.K28Z015.datum594.exponent Elkies28.K28Z015.datum595.exponent Elkies28.K28Z015.datum596.exponent
    Elkies28.K28Z015.datum594.root Elkies28.K28Z015.datum595.root Elkies28.K28Z015.datum596.root
    63011 63012 63013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum594 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum594 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum594 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum595 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum595 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum595 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum596 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum596 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum596 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144144) =
      [(63011, 2), (63012, 2), (63013, 2)])

/-- Fully split scalar CSR row 144145, above 789959. -/
theorem row_144145 : ordinaryPi (FullData.A.row (144145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789959) := ⟨Elkies28.K28Z015.datum597.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144145 : Fin 149155) 789959
    Elkies28.K28Z015.datum597.translatedRoot Elkies28.K28Z015.datum598.translatedRoot Elkies28.K28Z015.datum599.translatedRoot
    Elkies28.K28Z015.datum597.exponent Elkies28.K28Z015.datum598.exponent Elkies28.K28Z015.datum599.exponent
    Elkies28.K28Z015.datum597.root Elkies28.K28Z015.datum598.root Elkies28.K28Z015.datum599.root
    63014 63015 63016
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum597 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum597 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum597 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum598 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum598 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum598 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum599 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum599 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum599 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63016, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144145) =
      [(63014, 2), (63015, 2), (63016, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
