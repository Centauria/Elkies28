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
/-- Fully split scalar CSR row 144246, above 797021. -/
theorem row_144246 : ordinaryPi (FullData.A.row (144246 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 797021) := ⟨Elkies28.K28Z016.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144246 : Fin 149155) 797021
    Elkies28.K28Z016.datum167.translatedRoot Elkies28.K28Z016.datum168.translatedRoot Elkies28.K28Z016.datum169.translatedRoot
    Elkies28.K28Z016.datum167.exponent Elkies28.K28Z016.datum168.exponent Elkies28.K28Z016.datum169.exponent
    Elkies28.K28Z016.datum167.root Elkies28.K28Z016.datum168.root Elkies28.K28Z016.datum169.root
    63584 63585 63586
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum167 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum167 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum167 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum168 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum168 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum168 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum169 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum169 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum169 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63586, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144246) =
      [(63584, 2), (63585, 2), (63586, 2)])

/-- Fully split scalar CSR row 144247, above 797057. -/
theorem row_144247 : ordinaryPi (FullData.A.row (144247 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 797057) := ⟨Elkies28.K28Z016.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144247 : Fin 149155) 797057
    Elkies28.K28Z016.datum173.translatedRoot Elkies28.K28Z016.datum174.translatedRoot Elkies28.K28Z016.datum175.translatedRoot
    Elkies28.K28Z016.datum173.exponent Elkies28.K28Z016.datum174.exponent Elkies28.K28Z016.datum175.exponent
    Elkies28.K28Z016.datum173.root Elkies28.K28Z016.datum174.root Elkies28.K28Z016.datum175.root
    63590 63591 63592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum173 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum173 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum173 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum174 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum174 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum174 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum175 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum175 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum175 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144247) =
      [(63590, 2), (63591, 2), (63592, 2)])

/-- Fully split scalar CSR row 144248, above 797131. -/
theorem row_144248 : ordinaryPi (FullData.A.row (144248 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 797131) := ⟨Elkies28.K28Z016.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144248 : Fin 149155) 797131
    Elkies28.K28Z016.datum178.translatedRoot Elkies28.K28Z016.datum179.translatedRoot Elkies28.K28Z016.datum180.translatedRoot
    Elkies28.K28Z016.datum178.exponent Elkies28.K28Z016.datum179.exponent Elkies28.K28Z016.datum180.exponent
    Elkies28.K28Z016.datum178.root Elkies28.K28Z016.datum179.root Elkies28.K28Z016.datum180.root
    63595 63596 63597
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum178 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum178 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum178 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum179 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum179 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum179 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum180 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum180 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum180 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63597, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144248) =
      [(63595, 2), (63596, 2), (63597, 2)])

/-- Fully split scalar CSR row 144249, above 797551. -/
theorem row_144249 : ordinaryPi (FullData.A.row (144249 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 797551) := ⟨Elkies28.K28Z016.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144249 : Fin 149155) 797551
    Elkies28.K28Z016.datum194.translatedRoot Elkies28.K28Z016.datum195.translatedRoot Elkies28.K28Z016.datum196.translatedRoot
    Elkies28.K28Z016.datum194.exponent Elkies28.K28Z016.datum195.exponent Elkies28.K28Z016.datum196.exponent
    Elkies28.K28Z016.datum194.root Elkies28.K28Z016.datum195.root Elkies28.K28Z016.datum196.root
    63611 63612 63613
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum194 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum194 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum194 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum195 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum195 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum195 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum196 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum196 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum196 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63613, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144249) =
      [(63611, 2), (63612, 2), (63613, 2)])

/-- Fully split scalar CSR row 144250, above 797627. -/
theorem row_144250 : ordinaryPi (FullData.A.row (144250 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 797627) := ⟨Elkies28.K28Z016.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144250 : Fin 149155) 797627
    Elkies28.K28Z016.datum201.translatedRoot Elkies28.K28Z016.datum202.translatedRoot Elkies28.K28Z016.datum203.translatedRoot
    Elkies28.K28Z016.datum201.exponent Elkies28.K28Z016.datum202.exponent Elkies28.K28Z016.datum203.exponent
    Elkies28.K28Z016.datum201.root Elkies28.K28Z016.datum202.root Elkies28.K28Z016.datum203.root
    63618 63619 63620
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum201 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum201 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum201 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum202 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum202 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum202 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum203 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum203 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum203 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63620, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144250) =
      [(63618, 2), (63619, 2), (63620, 2)])

/-- Fully split scalar CSR row 144251, above 797729. -/
theorem row_144251 : ordinaryPi (FullData.A.row (144251 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 797729) := ⟨Elkies28.K28Z016.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144251 : Fin 149155) 797729
    Elkies28.K28Z016.datum206.translatedRoot Elkies28.K28Z016.datum207.translatedRoot Elkies28.K28Z016.datum208.translatedRoot
    Elkies28.K28Z016.datum206.exponent Elkies28.K28Z016.datum207.exponent Elkies28.K28Z016.datum208.exponent
    Elkies28.K28Z016.datum206.root Elkies28.K28Z016.datum207.root Elkies28.K28Z016.datum208.root
    63623 63624 63625
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum206 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum206 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum206 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum207 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum207 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum207 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum208 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum208 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum208 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63625, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144251) =
      [(63623, 2), (63624, 2), (63625, 2)])

/-- Fully split scalar CSR row 144252, above 797869. -/
theorem row_144252 : ordinaryPi (FullData.A.row (144252 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 797869) := ⟨Elkies28.K28Z016.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144252 : Fin 149155) 797869
    Elkies28.K28Z016.datum211.translatedRoot Elkies28.K28Z016.datum212.translatedRoot Elkies28.K28Z016.datum213.translatedRoot
    Elkies28.K28Z016.datum211.exponent Elkies28.K28Z016.datum212.exponent Elkies28.K28Z016.datum213.exponent
    Elkies28.K28Z016.datum211.root Elkies28.K28Z016.datum212.root Elkies28.K28Z016.datum213.root
    63628 63629 63630
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum211 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum211 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum211 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum212 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum212 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum212 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum213 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum213 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum213 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63630, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144252) =
      [(63628, 2), (63629, 2), (63630, 2)])

/-- Fully split scalar CSR row 144253, above 797897. -/
theorem row_144253 : ordinaryPi (FullData.A.row (144253 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 797897) := ⟨Elkies28.K28Z016.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144253 : Fin 149155) 797897
    Elkies28.K28Z016.datum215.translatedRoot Elkies28.K28Z016.datum216.translatedRoot Elkies28.K28Z016.datum217.translatedRoot
    Elkies28.K28Z016.datum215.exponent Elkies28.K28Z016.datum216.exponent Elkies28.K28Z016.datum217.exponent
    Elkies28.K28Z016.datum215.root Elkies28.K28Z016.datum216.root Elkies28.K28Z016.datum217.root
    63632 63633 63634
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum215 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum215 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum215 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum216 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum216 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum216 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum217 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum217 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum217 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63634, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144253) =
      [(63632, 2), (63633, 2), (63634, 2)])

/-- Fully split scalar CSR row 144254, above 797933. -/
theorem row_144254 : ordinaryPi (FullData.A.row (144254 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 797933) := ⟨Elkies28.K28Z016.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144254 : Fin 149155) 797933
    Elkies28.K28Z016.datum218.translatedRoot Elkies28.K28Z016.datum219.translatedRoot Elkies28.K28Z016.datum220.translatedRoot
    Elkies28.K28Z016.datum218.exponent Elkies28.K28Z016.datum219.exponent Elkies28.K28Z016.datum220.exponent
    Elkies28.K28Z016.datum218.root Elkies28.K28Z016.datum219.root Elkies28.K28Z016.datum220.root
    63635 63636 63637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum218 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum218 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum218 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum219 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum219 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum219 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum220 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum220 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum220 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144254) =
      [(63635, 2), (63636, 2), (63637, 2)])

/-- Fully split scalar CSR row 144255, above 797947. -/
theorem row_144255 : ordinaryPi (FullData.A.row (144255 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 797947) := ⟨Elkies28.K28Z016.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144255 : Fin 149155) 797947
    Elkies28.K28Z016.datum221.translatedRoot Elkies28.K28Z016.datum222.translatedRoot Elkies28.K28Z016.datum223.translatedRoot
    Elkies28.K28Z016.datum221.exponent Elkies28.K28Z016.datum222.exponent Elkies28.K28Z016.datum223.exponent
    Elkies28.K28Z016.datum221.root Elkies28.K28Z016.datum222.root Elkies28.K28Z016.datum223.root
    63638 63639 63640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum221 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum221 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum221 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum222 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum222 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum222 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum223 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum223 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum223 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144255) =
      [(63638, 2), (63639, 2), (63640, 2)])

/-- Fully split scalar CSR row 144256, above 798067. -/
theorem row_144256 : ordinaryPi (FullData.A.row (144256 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 798067) := ⟨Elkies28.K28Z016.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144256 : Fin 149155) 798067
    Elkies28.K28Z016.datum227.translatedRoot Elkies28.K28Z016.datum228.translatedRoot Elkies28.K28Z016.datum229.translatedRoot
    Elkies28.K28Z016.datum227.exponent Elkies28.K28Z016.datum228.exponent Elkies28.K28Z016.datum229.exponent
    Elkies28.K28Z016.datum227.root Elkies28.K28Z016.datum228.root Elkies28.K28Z016.datum229.root
    63644 63645 63646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum227 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum227 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum227 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum228 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum228 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum228 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum229 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum229 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum229 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144256) =
      [(63644, 2), (63645, 2), (63646, 2)])

/-- Fully split scalar CSR row 144257, above 798079. -/
theorem row_144257 : ordinaryPi (FullData.A.row (144257 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 798079) := ⟨Elkies28.K28Z016.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144257 : Fin 149155) 798079
    Elkies28.K28Z016.datum231.translatedRoot Elkies28.K28Z016.datum232.translatedRoot Elkies28.K28Z016.datum233.translatedRoot
    Elkies28.K28Z016.datum231.exponent Elkies28.K28Z016.datum232.exponent Elkies28.K28Z016.datum233.exponent
    Elkies28.K28Z016.datum231.root Elkies28.K28Z016.datum232.root Elkies28.K28Z016.datum233.root
    63648 63649 63650
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum231 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum231 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum231 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum232 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum232 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum232 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum233 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum233 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum233 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63650, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144257) =
      [(63648, 2), (63649, 2), (63650, 2)])

/-- Fully split scalar CSR row 144258, above 798179. -/
theorem row_144258 : ordinaryPi (FullData.A.row (144258 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 798179) := ⟨Elkies28.K28Z016.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144258 : Fin 149155) 798179
    Elkies28.K28Z016.datum239.translatedRoot Elkies28.K28Z016.datum240.translatedRoot Elkies28.K28Z016.datum241.translatedRoot
    Elkies28.K28Z016.datum239.exponent Elkies28.K28Z016.datum240.exponent Elkies28.K28Z016.datum241.exponent
    Elkies28.K28Z016.datum239.root Elkies28.K28Z016.datum240.root Elkies28.K28Z016.datum241.root
    63656 63657 63658
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum239 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum239 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum239 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum240 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum240 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum240 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum241 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum241 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum241 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63658, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144258) =
      [(63656, 2), (63657, 2), (63658, 2)])

/-- Fully split scalar CSR row 144259, above 798221. -/
theorem row_144259 : ordinaryPi (FullData.A.row (144259 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 798221) := ⟨Elkies28.K28Z016.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144259 : Fin 149155) 798221
    Elkies28.K28Z016.datum244.translatedRoot Elkies28.K28Z016.datum245.translatedRoot Elkies28.K28Z016.datum246.translatedRoot
    Elkies28.K28Z016.datum244.exponent Elkies28.K28Z016.datum245.exponent Elkies28.K28Z016.datum246.exponent
    Elkies28.K28Z016.datum244.root Elkies28.K28Z016.datum245.root Elkies28.K28Z016.datum246.root
    63661 63662 63663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum244 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum244 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum244 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum245 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum245 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum245 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum246 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum246 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum246 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144259) =
      [(63661, 2), (63662, 2), (63663, 2)])

/-- Fully split scalar CSR row 144260, above 798503. -/
theorem row_144260 : ordinaryPi (FullData.A.row (144260 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 798503) := ⟨Elkies28.K28Z016.datum255.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144260 : Fin 149155) 798503
    Elkies28.K28Z016.datum255.translatedRoot Elkies28.K28Z016.datum256.translatedRoot Elkies28.K28Z016.datum257.translatedRoot
    Elkies28.K28Z016.datum255.exponent Elkies28.K28Z016.datum256.exponent Elkies28.K28Z016.datum257.exponent
    Elkies28.K28Z016.datum255.root Elkies28.K28Z016.datum256.root Elkies28.K28Z016.datum257.root
    63672 63673 63674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum255 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum255 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum255 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum256 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum256 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum256 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum257 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum257 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum257 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144260) =
      [(63672, 2), (63673, 2), (63674, 2)])

/-- Fully split scalar CSR row 144261, above 798667. -/
theorem row_144261 : ordinaryPi (FullData.A.row (144261 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 798667) := ⟨Elkies28.K28Z016.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144261 : Fin 149155) 798667
    Elkies28.K28Z016.datum264.translatedRoot Elkies28.K28Z016.datum265.translatedRoot Elkies28.K28Z016.datum266.translatedRoot
    Elkies28.K28Z016.datum264.exponent Elkies28.K28Z016.datum265.exponent Elkies28.K28Z016.datum266.exponent
    Elkies28.K28Z016.datum264.root Elkies28.K28Z016.datum265.root Elkies28.K28Z016.datum266.root
    63681 63682 63683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum264 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum264 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum264 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum265 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum265 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum265 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum266 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum266 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum266 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144261) =
      [(63681, 2), (63682, 2), (63683, 2)])

/-- Fully split scalar CSR row 144262, above 798799. -/
theorem row_144262 : ordinaryPi (FullData.A.row (144262 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 798799) := ⟨Elkies28.K28Z016.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144262 : Fin 149155) 798799
    Elkies28.K28Z016.datum272.translatedRoot Elkies28.K28Z016.datum273.translatedRoot Elkies28.K28Z016.datum274.translatedRoot
    Elkies28.K28Z016.datum272.exponent Elkies28.K28Z016.datum273.exponent Elkies28.K28Z016.datum274.exponent
    Elkies28.K28Z016.datum272.root Elkies28.K28Z016.datum273.root Elkies28.K28Z016.datum274.root
    63689 63690 63691
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum272 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum272 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum272 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum273 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum273 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum273 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum274 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum274 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum274 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63691, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144262) =
      [(63689, 2), (63690, 2), (63691, 2)])

/-- Fully split scalar CSR row 144263, above 798929. -/
theorem row_144263 : ordinaryPi (FullData.A.row (144263 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 798929) := ⟨Elkies28.K28Z016.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144263 : Fin 149155) 798929
    Elkies28.K28Z016.datum278.translatedRoot Elkies28.K28Z016.datum279.translatedRoot Elkies28.K28Z016.datum280.translatedRoot
    Elkies28.K28Z016.datum278.exponent Elkies28.K28Z016.datum279.exponent Elkies28.K28Z016.datum280.exponent
    Elkies28.K28Z016.datum278.root Elkies28.K28Z016.datum279.root Elkies28.K28Z016.datum280.root
    63695 63696 63697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum278 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum278 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum278 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum279 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum279 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum279 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum280 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum280 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum280 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144263) =
      [(63695, 2), (63696, 2), (63697, 2)])

/-- Fully split scalar CSR row 144264, above 798961. -/
theorem row_144264 : ordinaryPi (FullData.A.row (144264 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 798961) := ⟨Elkies28.K28Z016.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144264 : Fin 149155) 798961
    Elkies28.K28Z016.datum282.translatedRoot Elkies28.K28Z016.datum283.translatedRoot Elkies28.K28Z016.datum284.translatedRoot
    Elkies28.K28Z016.datum282.exponent Elkies28.K28Z016.datum283.exponent Elkies28.K28Z016.datum284.exponent
    Elkies28.K28Z016.datum282.root Elkies28.K28Z016.datum283.root Elkies28.K28Z016.datum284.root
    63699 63700 63701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum282 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum282 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum282 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum283 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum283 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum283 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum284 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum284 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum284 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144264) =
      [(63699, 2), (63700, 2), (63701, 2)])

/-- Fully split scalar CSR row 144265, above 799003. -/
theorem row_144265 : ordinaryPi (FullData.A.row (144265 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 799003) := ⟨Elkies28.K28Z016.datum285.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144265 : Fin 149155) 799003
    Elkies28.K28Z016.datum285.translatedRoot Elkies28.K28Z016.datum286.translatedRoot Elkies28.K28Z016.datum287.translatedRoot
    Elkies28.K28Z016.datum285.exponent Elkies28.K28Z016.datum286.exponent Elkies28.K28Z016.datum287.exponent
    Elkies28.K28Z016.datum285.root Elkies28.K28Z016.datum286.root Elkies28.K28Z016.datum287.root
    63702 63703 63704
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum285 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum285 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum285 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum286 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum286 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum286 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum287 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum287 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum287 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63704, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144265) =
      [(63702, 2), (63703, 2), (63704, 2)])

/-- Fully split scalar CSR row 144266, above 799021. -/
theorem row_144266 : ordinaryPi (FullData.A.row (144266 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 799021) := ⟨Elkies28.K28Z016.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144266 : Fin 149155) 799021
    Elkies28.K28Z016.datum288.translatedRoot Elkies28.K28Z016.datum289.translatedRoot Elkies28.K28Z016.datum290.translatedRoot
    Elkies28.K28Z016.datum288.exponent Elkies28.K28Z016.datum289.exponent Elkies28.K28Z016.datum290.exponent
    Elkies28.K28Z016.datum288.root Elkies28.K28Z016.datum289.root Elkies28.K28Z016.datum290.root
    63705 63706 63707
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum288 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum288 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum288 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum289 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum289 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum289 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum290 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum290 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum290 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63707, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144266) =
      [(63705, 2), (63706, 2), (63707, 2)])

/-- Fully split scalar CSR row 144267, above 799061. -/
theorem row_144267 : ordinaryPi (FullData.A.row (144267 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 799061) := ⟨Elkies28.K28Z016.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144267 : Fin 149155) 799061
    Elkies28.K28Z016.datum292.translatedRoot Elkies28.K28Z016.datum293.translatedRoot Elkies28.K28Z016.datum294.translatedRoot
    Elkies28.K28Z016.datum292.exponent Elkies28.K28Z016.datum293.exponent Elkies28.K28Z016.datum294.exponent
    Elkies28.K28Z016.datum292.root Elkies28.K28Z016.datum293.root Elkies28.K28Z016.datum294.root
    63709 63710 63711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum292 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum292 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum292 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum293 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum293 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum293 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum294 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum294 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum294 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144267) =
      [(63709, 2), (63710, 2), (63711, 2)])

/-- Fully split scalar CSR row 144268, above 799151. -/
theorem row_144268 : ordinaryPi (FullData.A.row (144268 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 799151) := ⟨Elkies28.K28Z016.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144268 : Fin 149155) 799151
    Elkies28.K28Z016.datum300.translatedRoot Elkies28.K28Z016.datum301.translatedRoot Elkies28.K28Z016.datum302.translatedRoot
    Elkies28.K28Z016.datum300.exponent Elkies28.K28Z016.datum301.exponent Elkies28.K28Z016.datum302.exponent
    Elkies28.K28Z016.datum300.root Elkies28.K28Z016.datum301.root Elkies28.K28Z016.datum302.root
    63717 63718 63719
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum300 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum300 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum300 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum301 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum301 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum301 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum302 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum302 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum302 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63719, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144268) =
      [(63717, 2), (63718, 2), (63719, 2)])

/-- Fully split scalar CSR row 144269, above 799259. -/
theorem row_144269 : ordinaryPi (FullData.A.row (144269 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 799259) := ⟨Elkies28.K28Z016.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144269 : Fin 149155) 799259
    Elkies28.K28Z016.datum305.translatedRoot Elkies28.K28Z016.datum306.translatedRoot Elkies28.K28Z016.datum307.translatedRoot
    Elkies28.K28Z016.datum305.exponent Elkies28.K28Z016.datum306.exponent Elkies28.K28Z016.datum307.exponent
    Elkies28.K28Z016.datum305.root Elkies28.K28Z016.datum306.root Elkies28.K28Z016.datum307.root
    63722 63723 63724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum305 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum305 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum305 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum306 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum306 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum306 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum307 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum307 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum307 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144269) =
      [(63722, 2), (63723, 2), (63724, 2)])

/-- Fully split scalar CSR row 144270, above 799307. -/
theorem row_144270 : ordinaryPi (FullData.A.row (144270 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 799307) := ⟨Elkies28.K28Z016.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144270 : Fin 149155) 799307
    Elkies28.K28Z016.datum310.translatedRoot Elkies28.K28Z016.datum311.translatedRoot Elkies28.K28Z016.datum312.translatedRoot
    Elkies28.K28Z016.datum310.exponent Elkies28.K28Z016.datum311.exponent Elkies28.K28Z016.datum312.exponent
    Elkies28.K28Z016.datum310.root Elkies28.K28Z016.datum311.root Elkies28.K28Z016.datum312.root
    63727 63728 63729
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum310 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum310 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum310 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum311 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum311 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum311 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum312 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum312 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum312 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63729, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144270) =
      [(63727, 2), (63728, 2), (63729, 2)])

/-- Fully split scalar CSR row 144271, above 799343. -/
theorem row_144271 : ordinaryPi (FullData.A.row (144271 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 799343) := ⟨Elkies28.K28Z016.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144271 : Fin 149155) 799343
    Elkies28.K28Z016.datum313.translatedRoot Elkies28.K28Z016.datum314.translatedRoot Elkies28.K28Z016.datum315.translatedRoot
    Elkies28.K28Z016.datum313.exponent Elkies28.K28Z016.datum314.exponent Elkies28.K28Z016.datum315.exponent
    Elkies28.K28Z016.datum313.root Elkies28.K28Z016.datum314.root Elkies28.K28Z016.datum315.root
    63730 63731 63732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum313 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum313 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum313 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum314 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum314 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum314 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum315 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum315 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum315 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144271) =
      [(63730, 2), (63731, 2), (63732, 2)])

/-- Fully split scalar CSR row 144272, above 799361. -/
theorem row_144272 : ordinaryPi (FullData.A.row (144272 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 799361) := ⟨Elkies28.K28Z016.datum316.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144272 : Fin 149155) 799361
    Elkies28.K28Z016.datum316.translatedRoot Elkies28.K28Z016.datum317.translatedRoot Elkies28.K28Z016.datum318.translatedRoot
    Elkies28.K28Z016.datum316.exponent Elkies28.K28Z016.datum317.exponent Elkies28.K28Z016.datum318.exponent
    Elkies28.K28Z016.datum316.root Elkies28.K28Z016.datum317.root Elkies28.K28Z016.datum318.root
    63733 63734 63735
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum316 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum316 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum316 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum317 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum317 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum317 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum318 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum318 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum318 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63735, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144272) =
      [(63733, 2), (63734, 2), (63735, 2)])

/-- Fully split scalar CSR row 144273, above 799543. -/
theorem row_144273 : ordinaryPi (FullData.A.row (144273 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 799543) := ⟨Elkies28.K28Z016.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144273 : Fin 149155) 799543
    Elkies28.K28Z016.datum330.translatedRoot Elkies28.K28Z016.datum331.translatedRoot Elkies28.K28Z016.datum332.translatedRoot
    Elkies28.K28Z016.datum330.exponent Elkies28.K28Z016.datum331.exponent Elkies28.K28Z016.datum332.exponent
    Elkies28.K28Z016.datum330.root Elkies28.K28Z016.datum331.root Elkies28.K28Z016.datum332.root
    63747 63748 63749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum330 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum330 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum330 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum331 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum331 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum331 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum332 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum332 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum332 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144273) =
      [(63747, 2), (63748, 2), (63749, 2)])

/-- Fully split scalar CSR row 144274, above 800119. -/
theorem row_144274 : ordinaryPi (FullData.A.row (144274 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 800119) := ⟨Elkies28.K28Z016.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144274 : Fin 149155) 800119
    Elkies28.K28Z016.datum361.translatedRoot Elkies28.K28Z016.datum362.translatedRoot Elkies28.K28Z016.datum363.translatedRoot
    Elkies28.K28Z016.datum361.exponent Elkies28.K28Z016.datum362.exponent Elkies28.K28Z016.datum363.exponent
    Elkies28.K28Z016.datum361.root Elkies28.K28Z016.datum362.root Elkies28.K28Z016.datum363.root
    63778 63779 63780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum361 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum361 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum361 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum362 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum362 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum362 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum363 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum363 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum363 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144274) =
      [(63778, 2), (63779, 2), (63780, 2)])

/-- Fully split scalar CSR row 144275, above 800237. -/
theorem row_144275 : ordinaryPi (FullData.A.row (144275 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 800237) := ⟨Elkies28.K28Z016.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144275 : Fin 149155) 800237
    Elkies28.K28Z016.datum371.translatedRoot Elkies28.K28Z016.datum372.translatedRoot Elkies28.K28Z016.datum373.translatedRoot
    Elkies28.K28Z016.datum371.exponent Elkies28.K28Z016.datum372.exponent Elkies28.K28Z016.datum373.exponent
    Elkies28.K28Z016.datum371.root Elkies28.K28Z016.datum372.root Elkies28.K28Z016.datum373.root
    63788 63789 63790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum371 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum371 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum371 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum372 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum372 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum372 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum373 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum373 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum373 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144275) =
      [(63788, 2), (63789, 2), (63790, 2)])

/-- Fully split scalar CSR row 144276, above 800291. -/
theorem row_144276 : ordinaryPi (FullData.A.row (144276 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 800291) := ⟨Elkies28.K28Z016.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144276 : Fin 149155) 800291
    Elkies28.K28Z016.datum376.translatedRoot Elkies28.K28Z016.datum377.translatedRoot Elkies28.K28Z016.datum378.translatedRoot
    Elkies28.K28Z016.datum376.exponent Elkies28.K28Z016.datum377.exponent Elkies28.K28Z016.datum378.exponent
    Elkies28.K28Z016.datum376.root Elkies28.K28Z016.datum377.root Elkies28.K28Z016.datum378.root
    63793 63794 63795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum376 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum376 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum376 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum377 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum377 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum377 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum378 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum378 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum378 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144276) =
      [(63793, 2), (63794, 2), (63795, 2)])

/-- Fully split scalar CSR row 144277, above 800311. -/
theorem row_144277 : ordinaryPi (FullData.A.row (144277 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 800311) := ⟨Elkies28.K28Z016.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144277 : Fin 149155) 800311
    Elkies28.K28Z016.datum379.translatedRoot Elkies28.K28Z016.datum380.translatedRoot Elkies28.K28Z016.datum381.translatedRoot
    Elkies28.K28Z016.datum379.exponent Elkies28.K28Z016.datum380.exponent Elkies28.K28Z016.datum381.exponent
    Elkies28.K28Z016.datum379.root Elkies28.K28Z016.datum380.root Elkies28.K28Z016.datum381.root
    63796 63797 63798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum379 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum379 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum379 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum380 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum380 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum380 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum381 ∈ Elkies28.K28C318.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum381 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum381 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144277) =
      [(63796, 2), (63797, 2), (63798, 2)])

/-- Fully split scalar CSR row 144278, above 800351. -/
theorem row_144278 : ordinaryPi (FullData.A.row (144278 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 800351) := ⟨Elkies28.K28Z016.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144278 : Fin 149155) 800351
    Elkies28.K28Z016.datum383.translatedRoot Elkies28.K28Z016.datum384.translatedRoot Elkies28.K28Z016.datum385.translatedRoot
    Elkies28.K28Z016.datum383.exponent Elkies28.K28Z016.datum384.exponent Elkies28.K28Z016.datum385.exponent
    Elkies28.K28Z016.datum383.root Elkies28.K28Z016.datum384.root Elkies28.K28Z016.datum385.root
    63800 63801 63802
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum383 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum383 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum383 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum384 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum384 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum384 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum385 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum385 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum385 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63802, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144278) =
      [(63800, 2), (63801, 2), (63802, 2)])

/-- Fully split scalar CSR row 144279, above 800419. -/
theorem row_144279 : ordinaryPi (FullData.A.row (144279 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 800419) := ⟨Elkies28.K28Z016.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144279 : Fin 149155) 800419
    Elkies28.K28Z016.datum388.translatedRoot Elkies28.K28Z016.datum389.translatedRoot Elkies28.K28Z016.datum390.translatedRoot
    Elkies28.K28Z016.datum388.exponent Elkies28.K28Z016.datum389.exponent Elkies28.K28Z016.datum390.exponent
    Elkies28.K28Z016.datum388.root Elkies28.K28Z016.datum389.root Elkies28.K28Z016.datum390.root
    63805 63806 63807
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum388 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum388 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum388 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum389 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum389 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum389 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum390 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum390 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum390 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63807, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144279) =
      [(63805, 2), (63806, 2), (63807, 2)])

/-- Fully split scalar CSR row 144280, above 800441. -/
theorem row_144280 : ordinaryPi (FullData.A.row (144280 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 800441) := ⟨Elkies28.K28Z016.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144280 : Fin 149155) 800441
    Elkies28.K28Z016.datum391.translatedRoot Elkies28.K28Z016.datum392.translatedRoot Elkies28.K28Z016.datum393.translatedRoot
    Elkies28.K28Z016.datum391.exponent Elkies28.K28Z016.datum392.exponent Elkies28.K28Z016.datum393.exponent
    Elkies28.K28Z016.datum391.root Elkies28.K28Z016.datum392.root Elkies28.K28Z016.datum393.root
    63808 63809 63810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum391 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum391 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum391 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum392 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum392 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum392 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum393 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum393 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum393 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144280) =
      [(63808, 2), (63809, 2), (63810, 2)])

/-- Fully split scalar CSR row 144281, above 800483. -/
theorem row_144281 : ordinaryPi (FullData.A.row (144281 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 800483) := ⟨Elkies28.K28Z016.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144281 : Fin 149155) 800483
    Elkies28.K28Z016.datum396.translatedRoot Elkies28.K28Z016.datum397.translatedRoot Elkies28.K28Z016.datum398.translatedRoot
    Elkies28.K28Z016.datum396.exponent Elkies28.K28Z016.datum397.exponent Elkies28.K28Z016.datum398.exponent
    Elkies28.K28Z016.datum396.root Elkies28.K28Z016.datum397.root Elkies28.K28Z016.datum398.root
    63813 63814 63815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum396 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum396 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum396 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum397 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum397 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum397 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum398 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum398 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum398 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144281) =
      [(63813, 2), (63814, 2), (63815, 2)])

/-- Fully split scalar CSR row 144282, above 800599. -/
theorem row_144282 : ordinaryPi (FullData.A.row (144282 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 800599) := ⟨Elkies28.K28Z016.datum407.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144282 : Fin 149155) 800599
    Elkies28.K28Z016.datum407.translatedRoot Elkies28.K28Z016.datum408.translatedRoot Elkies28.K28Z016.datum409.translatedRoot
    Elkies28.K28Z016.datum407.exponent Elkies28.K28Z016.datum408.exponent Elkies28.K28Z016.datum409.exponent
    Elkies28.K28Z016.datum407.root Elkies28.K28Z016.datum408.root Elkies28.K28Z016.datum409.root
    63824 63825 63826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum407 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum407 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum407 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum408 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum408 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum408 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum409 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum409 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum409 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144282) =
      [(63824, 2), (63825, 2), (63826, 2)])

/-- Fully split scalar CSR row 144283, above 800687. -/
theorem row_144283 : ordinaryPi (FullData.A.row (144283 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 800687) := ⟨Elkies28.K28Z016.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144283 : Fin 149155) 800687
    Elkies28.K28Z016.datum415.translatedRoot Elkies28.K28Z016.datum416.translatedRoot Elkies28.K28Z016.datum417.translatedRoot
    Elkies28.K28Z016.datum415.exponent Elkies28.K28Z016.datum416.exponent Elkies28.K28Z016.datum417.exponent
    Elkies28.K28Z016.datum415.root Elkies28.K28Z016.datum416.root Elkies28.K28Z016.datum417.root
    63832 63833 63834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum415 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum415 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum415 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum416 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum416 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum416 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum417 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum417 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum417 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144283) =
      [(63832, 2), (63833, 2), (63834, 2)])

/-- Fully split scalar CSR row 144284, above 800759. -/
theorem row_144284 : ordinaryPi (FullData.A.row (144284 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 800759) := ⟨Elkies28.K28Z016.datum423.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144284 : Fin 149155) 800759
    Elkies28.K28Z016.datum423.translatedRoot Elkies28.K28Z016.datum424.translatedRoot Elkies28.K28Z016.datum425.translatedRoot
    Elkies28.K28Z016.datum423.exponent Elkies28.K28Z016.datum424.exponent Elkies28.K28Z016.datum425.exponent
    Elkies28.K28Z016.datum423.root Elkies28.K28Z016.datum424.root Elkies28.K28Z016.datum425.root
    63840 63841 63842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum423 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum423 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum423 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum424 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum424 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum424 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum425 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum425 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum425 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144284) =
      [(63840, 2), (63841, 2), (63842, 2)])

/-- Fully split scalar CSR row 144285, above 800903. -/
theorem row_144285 : ordinaryPi (FullData.A.row (144285 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 800903) := ⟨Elkies28.K28Z016.datum429.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144285 : Fin 149155) 800903
    Elkies28.K28Z016.datum429.translatedRoot Elkies28.K28Z016.datum430.translatedRoot Elkies28.K28Z016.datum431.translatedRoot
    Elkies28.K28Z016.datum429.exponent Elkies28.K28Z016.datum430.exponent Elkies28.K28Z016.datum431.exponent
    Elkies28.K28Z016.datum429.root Elkies28.K28Z016.datum430.root Elkies28.K28Z016.datum431.root
    63846 63847 63848
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum429 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum429 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum429 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum430 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum430 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum430 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum431 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum431 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum431 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63848, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144285) =
      [(63846, 2), (63847, 2), (63848, 2)])

/-- Fully split scalar CSR row 144286, above 800959. -/
theorem row_144286 : ordinaryPi (FullData.A.row (144286 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 800959) := ⟨Elkies28.K28Z016.datum434.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144286 : Fin 149155) 800959
    Elkies28.K28Z016.datum434.translatedRoot Elkies28.K28Z016.datum435.translatedRoot Elkies28.K28Z016.datum436.translatedRoot
    Elkies28.K28Z016.datum434.exponent Elkies28.K28Z016.datum435.exponent Elkies28.K28Z016.datum436.exponent
    Elkies28.K28Z016.datum434.root Elkies28.K28Z016.datum435.root Elkies28.K28Z016.datum436.root
    63851 63852 63853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum434 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum434 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum434 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum435 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum435 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum435 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum436 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum436 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum436 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144286) =
      [(63851, 2), (63852, 2), (63853, 2)])

/-- Fully split scalar CSR row 144287, above 800971. -/
theorem row_144287 : ordinaryPi (FullData.A.row (144287 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 800971) := ⟨Elkies28.K28Z016.datum437.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144287 : Fin 149155) 800971
    Elkies28.K28Z016.datum437.translatedRoot Elkies28.K28Z016.datum438.translatedRoot Elkies28.K28Z016.datum439.translatedRoot
    Elkies28.K28Z016.datum437.exponent Elkies28.K28Z016.datum438.exponent Elkies28.K28Z016.datum439.exponent
    Elkies28.K28Z016.datum437.root Elkies28.K28Z016.datum438.root Elkies28.K28Z016.datum439.root
    63854 63855 63856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum437 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum437 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum437 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum438 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum438 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum438 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum439 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum439 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum439 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144287) =
      [(63854, 2), (63855, 2), (63856, 2)])

/-- Fully split scalar CSR row 144288, above 801001. -/
theorem row_144288 : ordinaryPi (FullData.A.row (144288 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 801001) := ⟨Elkies28.K28Z016.datum443.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144288 : Fin 149155) 801001
    Elkies28.K28Z016.datum443.translatedRoot Elkies28.K28Z016.datum444.translatedRoot Elkies28.K28Z016.datum445.translatedRoot
    Elkies28.K28Z016.datum443.exponent Elkies28.K28Z016.datum444.exponent Elkies28.K28Z016.datum445.exponent
    Elkies28.K28Z016.datum443.root Elkies28.K28Z016.datum444.root Elkies28.K28Z016.datum445.root
    63860 63861 63862
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum443 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum443 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum443 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum444 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum444 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum444 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum445 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum445 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum445 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63862, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144288) =
      [(63860, 2), (63861, 2), (63862, 2)])

/-- Fully split scalar CSR row 144289, above 801077. -/
theorem row_144289 : ordinaryPi (FullData.A.row (144289 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 801077) := ⟨Elkies28.K28Z016.datum448.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144289 : Fin 149155) 801077
    Elkies28.K28Z016.datum448.translatedRoot Elkies28.K28Z016.datum449.translatedRoot Elkies28.K28Z016.datum450.translatedRoot
    Elkies28.K28Z016.datum448.exponent Elkies28.K28Z016.datum449.exponent Elkies28.K28Z016.datum450.exponent
    Elkies28.K28Z016.datum448.root Elkies28.K28Z016.datum449.root Elkies28.K28Z016.datum450.root
    63865 63866 63867
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum448 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum448 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum448 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum449 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum449 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum449 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum450 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum450 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum450 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63867, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144289) =
      [(63865, 2), (63866, 2), (63867, 2)])

/-- Fully split scalar CSR row 144290, above 801289. -/
theorem row_144290 : ordinaryPi (FullData.A.row (144290 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 801289) := ⟨Elkies28.K28Z016.datum457.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144290 : Fin 149155) 801289
    Elkies28.K28Z016.datum457.translatedRoot Elkies28.K28Z016.datum458.translatedRoot Elkies28.K28Z016.datum459.translatedRoot
    Elkies28.K28Z016.datum457.exponent Elkies28.K28Z016.datum458.exponent Elkies28.K28Z016.datum459.exponent
    Elkies28.K28Z016.datum457.root Elkies28.K28Z016.datum458.root Elkies28.K28Z016.datum459.root
    63874 63875 63876
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum457 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum457 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum457 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum458 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum458 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum458 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum459 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum459 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum459 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63876, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144290) =
      [(63874, 2), (63875, 2), (63876, 2)])

/-- Fully split scalar CSR row 144291, above 801301. -/
theorem row_144291 : ordinaryPi (FullData.A.row (144291 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 801301) := ⟨Elkies28.K28Z016.datum461.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144291 : Fin 149155) 801301
    Elkies28.K28Z016.datum461.translatedRoot Elkies28.K28Z016.datum462.translatedRoot Elkies28.K28Z016.datum463.translatedRoot
    Elkies28.K28Z016.datum461.exponent Elkies28.K28Z016.datum462.exponent Elkies28.K28Z016.datum463.exponent
    Elkies28.K28Z016.datum461.root Elkies28.K28Z016.datum462.root Elkies28.K28Z016.datum463.root
    63878 63879 63880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum461 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum461 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum461 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum462 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum462 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum462 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum463 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum463 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum463 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144291) =
      [(63878, 2), (63879, 2), (63880, 2)])

/-- Fully split scalar CSR row 144292, above 801349. -/
theorem row_144292 : ordinaryPi (FullData.A.row (144292 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 801349) := ⟨Elkies28.K28Z016.datum467.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144292 : Fin 149155) 801349
    Elkies28.K28Z016.datum467.translatedRoot Elkies28.K28Z016.datum468.translatedRoot Elkies28.K28Z016.datum469.translatedRoot
    Elkies28.K28Z016.datum467.exponent Elkies28.K28Z016.datum468.exponent Elkies28.K28Z016.datum469.exponent
    Elkies28.K28Z016.datum467.root Elkies28.K28Z016.datum468.root Elkies28.K28Z016.datum469.root
    63884 63885 63886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum467 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum467 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum467 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum468 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum468 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum468 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum469 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum469 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum469 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144292) =
      [(63884, 2), (63885, 2), (63886, 2)])

/-- Fully split scalar CSR row 144293, above 802031. -/
theorem row_144293 : ordinaryPi (FullData.A.row (144293 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 802031) := ⟨Elkies28.K28Z016.datum492.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144293 : Fin 149155) 802031
    Elkies28.K28Z016.datum492.translatedRoot Elkies28.K28Z016.datum493.translatedRoot Elkies28.K28Z016.datum494.translatedRoot
    Elkies28.K28Z016.datum492.exponent Elkies28.K28Z016.datum493.exponent Elkies28.K28Z016.datum494.exponent
    Elkies28.K28Z016.datum492.root Elkies28.K28Z016.datum493.root Elkies28.K28Z016.datum494.root
    63909 63910 63911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum492 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum492 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum492 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum493 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum493 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum493 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum494 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum494 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum494 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144293) =
      [(63909, 2), (63910, 2), (63911, 2)])

/-- Fully split scalar CSR row 144294, above 802037. -/
theorem row_144294 : ordinaryPi (FullData.A.row (144294 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 802037) := ⟨Elkies28.K28Z016.datum495.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144294 : Fin 149155) 802037
    Elkies28.K28Z016.datum495.translatedRoot Elkies28.K28Z016.datum496.translatedRoot Elkies28.K28Z016.datum497.translatedRoot
    Elkies28.K28Z016.datum495.exponent Elkies28.K28Z016.datum496.exponent Elkies28.K28Z016.datum497.exponent
    Elkies28.K28Z016.datum495.root Elkies28.K28Z016.datum496.root Elkies28.K28Z016.datum497.root
    63912 63913 63914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum495 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum495 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum495 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum496 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum496 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum496 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum497 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum497 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum497 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144294) =
      [(63912, 2), (63913, 2), (63914, 2)])

/-- Fully split scalar CSR row 144295, above 802163. -/
theorem row_144295 : ordinaryPi (FullData.A.row (144295 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 802163) := ⟨Elkies28.K28Z016.datum505.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144295 : Fin 149155) 802163
    Elkies28.K28Z016.datum505.translatedRoot Elkies28.K28Z016.datum506.translatedRoot Elkies28.K28Z016.datum507.translatedRoot
    Elkies28.K28Z016.datum505.exponent Elkies28.K28Z016.datum506.exponent Elkies28.K28Z016.datum507.exponent
    Elkies28.K28Z016.datum505.root Elkies28.K28Z016.datum506.root Elkies28.K28Z016.datum507.root
    63922 63923 63924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum505 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum505 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum505 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum506 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum506 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum506 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum507 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum507 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum507 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144295) =
      [(63922, 2), (63923, 2), (63924, 2)])

/-- Fully split scalar CSR row 144296, above 802181. -/
theorem row_144296 : ordinaryPi (FullData.A.row (144296 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 802181) := ⟨Elkies28.K28Z016.datum508.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144296 : Fin 149155) 802181
    Elkies28.K28Z016.datum508.translatedRoot Elkies28.K28Z016.datum509.translatedRoot Elkies28.K28Z016.datum510.translatedRoot
    Elkies28.K28Z016.datum508.exponent Elkies28.K28Z016.datum509.exponent Elkies28.K28Z016.datum510.exponent
    Elkies28.K28Z016.datum508.root Elkies28.K28Z016.datum509.root Elkies28.K28Z016.datum510.root
    63925 63926 63927
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum508 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum508 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum508 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum509 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum509 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum509 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum510 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum510 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum510 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63927, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144296) =
      [(63925, 2), (63926, 2), (63927, 2)])

/-- Fully split scalar CSR row 144297, above 802499. -/
theorem row_144297 : ordinaryPi (FullData.A.row (144297 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 802499) := ⟨Elkies28.K28Z016.datum519.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144297 : Fin 149155) 802499
    Elkies28.K28Z016.datum519.translatedRoot Elkies28.K28Z016.datum520.translatedRoot Elkies28.K28Z016.datum521.translatedRoot
    Elkies28.K28Z016.datum519.exponent Elkies28.K28Z016.datum520.exponent Elkies28.K28Z016.datum521.exponent
    Elkies28.K28Z016.datum519.root Elkies28.K28Z016.datum520.root Elkies28.K28Z016.datum521.root
    63936 63937 63938
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum519 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum519 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum519 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum520 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum520 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum520 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum521 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum521 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum521 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63938, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144297) =
      [(63936, 2), (63937, 2), (63938, 2)])

/-- Fully split scalar CSR row 144298, above 802979. -/
theorem row_144298 : ordinaryPi (FullData.A.row (144298 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 802979) := ⟨Elkies28.K28Z016.datum539.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144298 : Fin 149155) 802979
    Elkies28.K28Z016.datum539.translatedRoot Elkies28.K28Z016.datum540.translatedRoot Elkies28.K28Z016.datum541.translatedRoot
    Elkies28.K28Z016.datum539.exponent Elkies28.K28Z016.datum540.exponent Elkies28.K28Z016.datum541.exponent
    Elkies28.K28Z016.datum539.root Elkies28.K28Z016.datum540.root Elkies28.K28Z016.datum541.root
    63956 63957 63958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum539 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum539 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum539 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum540 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum540 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum540 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum541 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum541 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum541 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144298) =
      [(63956, 2), (63957, 2), (63958, 2)])

/-- Fully split scalar CSR row 144299, above 803027. -/
theorem row_144299 : ordinaryPi (FullData.A.row (144299 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 803027) := ⟨Elkies28.K28Z016.datum542.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144299 : Fin 149155) 803027
    Elkies28.K28Z016.datum542.translatedRoot Elkies28.K28Z016.datum543.translatedRoot Elkies28.K28Z016.datum544.translatedRoot
    Elkies28.K28Z016.datum542.exponent Elkies28.K28Z016.datum543.exponent Elkies28.K28Z016.datum544.exponent
    Elkies28.K28Z016.datum542.root Elkies28.K28Z016.datum543.root Elkies28.K28Z016.datum544.root
    63959 63960 63961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum542 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum542 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum542 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum543 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum543 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum543 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum544 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum544 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum544 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144299) =
      [(63959, 2), (63960, 2), (63961, 2)])

/-- Fully split scalar CSR row 144300, above 803119. -/
theorem row_144300 : ordinaryPi (FullData.A.row (144300 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 803119) := ⟨Elkies28.K28Z016.datum548.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144300 : Fin 149155) 803119
    Elkies28.K28Z016.datum548.translatedRoot Elkies28.K28Z016.datum549.translatedRoot Elkies28.K28Z016.datum550.translatedRoot
    Elkies28.K28Z016.datum548.exponent Elkies28.K28Z016.datum549.exponent Elkies28.K28Z016.datum550.exponent
    Elkies28.K28Z016.datum548.root Elkies28.K28Z016.datum549.root Elkies28.K28Z016.datum550.root
    63965 63966 63967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum548 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum548 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum548 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum549 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum549 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum549 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum550 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum550 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum550 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144300) =
      [(63965, 2), (63966, 2), (63967, 2)])

/-- Fully split scalar CSR row 144301, above 803207. -/
theorem row_144301 : ordinaryPi (FullData.A.row (144301 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 803207) := ⟨Elkies28.K28Z016.datum553.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144301 : Fin 149155) 803207
    Elkies28.K28Z016.datum553.translatedRoot Elkies28.K28Z016.datum554.translatedRoot Elkies28.K28Z016.datum555.translatedRoot
    Elkies28.K28Z016.datum553.exponent Elkies28.K28Z016.datum554.exponent Elkies28.K28Z016.datum555.exponent
    Elkies28.K28Z016.datum553.root Elkies28.K28Z016.datum554.root Elkies28.K28Z016.datum555.root
    63970 63971 63972
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum553 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum553 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum553 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum554 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum554 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum554 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum555 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum555 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum555 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63972, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144301) =
      [(63970, 2), (63971, 2), (63972, 2)])

/-- Fully split scalar CSR row 144302, above 803323. -/
theorem row_144302 : ordinaryPi (FullData.A.row (144302 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 803323) := ⟨Elkies28.K28Z016.datum560.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144302 : Fin 149155) 803323
    Elkies28.K28Z016.datum560.translatedRoot Elkies28.K28Z016.datum561.translatedRoot Elkies28.K28Z016.datum562.translatedRoot
    Elkies28.K28Z016.datum560.exponent Elkies28.K28Z016.datum561.exponent Elkies28.K28Z016.datum562.exponent
    Elkies28.K28Z016.datum560.root Elkies28.K28Z016.datum561.root Elkies28.K28Z016.datum562.root
    63977 63978 63979
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum560 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum560 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum560 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum561 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum561 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum561 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum562 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum562 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum562 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63979, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144302) =
      [(63977, 2), (63978, 2), (63979, 2)])

/-- Fully split scalar CSR row 144303, above 803333. -/
theorem row_144303 : ordinaryPi (FullData.A.row (144303 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 803333) := ⟨Elkies28.K28Z016.datum563.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144303 : Fin 149155) 803333
    Elkies28.K28Z016.datum563.translatedRoot Elkies28.K28Z016.datum564.translatedRoot Elkies28.K28Z016.datum565.translatedRoot
    Elkies28.K28Z016.datum563.exponent Elkies28.K28Z016.datum564.exponent Elkies28.K28Z016.datum565.exponent
    Elkies28.K28Z016.datum563.root Elkies28.K28Z016.datum564.root Elkies28.K28Z016.datum565.root
    63980 63981 63982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum563 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum563 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum563 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum564 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum564 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum564 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum565 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum565 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum565 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144303) =
      [(63980, 2), (63981, 2), (63982, 2)])

/-- Fully split scalar CSR row 144304, above 803449. -/
theorem row_144304 : ordinaryPi (FullData.A.row (144304 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 803449) := ⟨Elkies28.K28Z016.datum572.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144304 : Fin 149155) 803449
    Elkies28.K28Z016.datum572.translatedRoot Elkies28.K28Z016.datum573.translatedRoot Elkies28.K28Z016.datum574.translatedRoot
    Elkies28.K28Z016.datum572.exponent Elkies28.K28Z016.datum573.exponent Elkies28.K28Z016.datum574.exponent
    Elkies28.K28Z016.datum572.root Elkies28.K28Z016.datum573.root Elkies28.K28Z016.datum574.root
    63989 63990 63991
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum572 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum572 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum572 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum573 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum573 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum573 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum574 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum574 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum574 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63991, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144304) =
      [(63989, 2), (63990, 2), (63991, 2)])

/-- Fully split scalar CSR row 144305, above 803519. -/
theorem row_144305 : ordinaryPi (FullData.A.row (144305 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 803519) := ⟨Elkies28.K28Z016.datum579.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144305 : Fin 149155) 803519
    Elkies28.K28Z016.datum579.translatedRoot Elkies28.K28Z016.datum580.translatedRoot Elkies28.K28Z016.datum581.translatedRoot
    Elkies28.K28Z016.datum579.exponent Elkies28.K28Z016.datum580.exponent Elkies28.K28Z016.datum581.exponent
    Elkies28.K28Z016.datum579.root Elkies28.K28Z016.datum580.root Elkies28.K28Z016.datum581.root
    63996 63997 63998
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum579 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum579 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum579 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum580 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum580 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum580 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum581 ∈ Elkies28.K28C319.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum581 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum581 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63998, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144305) =
      [(63996, 2), (63997, 2), (63998, 2)])

/-- Fully split scalar CSR row 144306, above 803591. -/
theorem row_144306 : ordinaryPi (FullData.A.row (144306 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 803591) := ⟨Elkies28.K28Z016.datum584.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144306 : Fin 149155) 803591
    Elkies28.K28Z016.datum584.translatedRoot Elkies28.K28Z016.datum585.translatedRoot Elkies28.K28Z016.datum586.translatedRoot
    Elkies28.K28Z016.datum584.exponent Elkies28.K28Z016.datum585.exponent Elkies28.K28Z016.datum586.exponent
    Elkies28.K28Z016.datum584.root Elkies28.K28Z016.datum585.root Elkies28.K28Z016.datum586.root
    64001 64002 64003
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum584 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum584 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum584 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum585 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum585 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum585 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum586 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum586 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum586 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64003, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144306) =
      [(64001, 2), (64002, 2), (64003, 2)])

/-- Fully split scalar CSR row 144307, above 803611. -/
theorem row_144307 : ordinaryPi (FullData.A.row (144307 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 803611) := ⟨Elkies28.K28Z016.datum587.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144307 : Fin 149155) 803611
    Elkies28.K28Z016.datum587.translatedRoot Elkies28.K28Z016.datum588.translatedRoot Elkies28.K28Z016.datum589.translatedRoot
    Elkies28.K28Z016.datum587.exponent Elkies28.K28Z016.datum588.exponent Elkies28.K28Z016.datum589.exponent
    Elkies28.K28Z016.datum587.root Elkies28.K28Z016.datum588.root Elkies28.K28Z016.datum589.root
    64004 64005 64006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum587 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum587 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum587 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum588 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum588 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum588 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum589 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum589 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum589 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144307) =
      [(64004, 2), (64005, 2), (64006, 2)])

/-- Fully split scalar CSR row 144308, above 803623. -/
theorem row_144308 : ordinaryPi (FullData.A.row (144308 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 803623) := ⟨Elkies28.K28Z016.datum590.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144308 : Fin 149155) 803623
    Elkies28.K28Z016.datum590.translatedRoot Elkies28.K28Z016.datum591.translatedRoot Elkies28.K28Z016.datum592.translatedRoot
    Elkies28.K28Z016.datum590.exponent Elkies28.K28Z016.datum591.exponent Elkies28.K28Z016.datum592.exponent
    Elkies28.K28Z016.datum590.root Elkies28.K28Z016.datum591.root Elkies28.K28Z016.datum592.root
    64007 64008 64009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum590 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum590 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum590 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum591 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum591 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum591 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum592 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum592 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum592 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144308) =
      [(64007, 2), (64008, 2), (64009, 2)])

/-- Fully split scalar CSR row 144309, above 803651. -/
theorem row_144309 : ordinaryPi (FullData.A.row (144309 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 803651) := ⟨Elkies28.K28Z016.datum594.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144309 : Fin 149155) 803651
    Elkies28.K28Z016.datum594.translatedRoot Elkies28.K28Z016.datum595.translatedRoot Elkies28.K28Z016.datum596.translatedRoot
    Elkies28.K28Z016.datum594.exponent Elkies28.K28Z016.datum595.exponent Elkies28.K28Z016.datum596.exponent
    Elkies28.K28Z016.datum594.root Elkies28.K28Z016.datum595.root Elkies28.K28Z016.datum596.root
    64011 64012 64013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum594 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum594 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum594 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum595 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum595 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum595 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum596 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum596 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum596 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144309) =
      [(64011, 2), (64012, 2), (64013, 2)])

/-- Fully split scalar CSR row 144310, above 803729. -/
theorem row_144310 : ordinaryPi (FullData.A.row (144310 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 803729) := ⟨Elkies28.K28Z016.datum601.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144310 : Fin 149155) 803729
    Elkies28.K28Z016.datum601.translatedRoot Elkies28.K28Z016.datum602.translatedRoot Elkies28.K28Z016.datum603.translatedRoot
    Elkies28.K28Z016.datum601.exponent Elkies28.K28Z016.datum602.exponent Elkies28.K28Z016.datum603.exponent
    Elkies28.K28Z016.datum601.root Elkies28.K28Z016.datum602.root Elkies28.K28Z016.datum603.root
    64018 64019 64020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum601 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum601 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum601 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum602 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum602 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum602 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum603 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum603 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum603 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144310) =
      [(64018, 2), (64019, 2), (64020, 2)])

/-- Fully split scalar CSR row 144311, above 803977. -/
theorem row_144311 : ordinaryPi (FullData.A.row (144311 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 803977) := ⟨Elkies28.K28Z016.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144311 : Fin 149155) 803977
    Elkies28.K28Z016.datum610.translatedRoot Elkies28.K28Z016.datum611.translatedRoot Elkies28.K28Z016.datum612.translatedRoot
    Elkies28.K28Z016.datum610.exponent Elkies28.K28Z016.datum611.exponent Elkies28.K28Z016.datum612.exponent
    Elkies28.K28Z016.datum610.root Elkies28.K28Z016.datum611.root Elkies28.K28Z016.datum612.root
    64027 64028 64029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum610 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum610 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum610 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum611 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum611 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum611 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum612 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum612 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum612 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144311) =
      [(64027, 2), (64028, 2), (64029, 2)])

/-- Fully split scalar CSR row 144312, above 804017. -/
theorem row_144312 : ordinaryPi (FullData.A.row (144312 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804017) := ⟨Elkies28.K28Z016.datum615.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144312 : Fin 149155) 804017
    Elkies28.K28Z016.datum615.translatedRoot Elkies28.K28Z016.datum616.translatedRoot Elkies28.K28Z016.datum617.translatedRoot
    Elkies28.K28Z016.datum615.exponent Elkies28.K28Z016.datum616.exponent Elkies28.K28Z016.datum617.exponent
    Elkies28.K28Z016.datum615.root Elkies28.K28Z016.datum616.root Elkies28.K28Z016.datum617.root
    64032 64033 64034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum615 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum615 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum615 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum616 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum616 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum616 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum617 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum617 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum617 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144312) =
      [(64032, 2), (64033, 2), (64034, 2)])

/-- Fully split scalar CSR row 144313, above 804077. -/
theorem row_144313 : ordinaryPi (FullData.A.row (144313 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804077) := ⟨Elkies28.K28Z016.datum620.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144313 : Fin 149155) 804077
    Elkies28.K28Z016.datum620.translatedRoot Elkies28.K28Z016.datum621.translatedRoot Elkies28.K28Z016.datum622.translatedRoot
    Elkies28.K28Z016.datum620.exponent Elkies28.K28Z016.datum621.exponent Elkies28.K28Z016.datum622.exponent
    Elkies28.K28Z016.datum620.root Elkies28.K28Z016.datum621.root Elkies28.K28Z016.datum622.root
    64037 64038 64039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum620 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum620 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum620 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum621 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum621 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum621 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum622 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum622 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum622 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144313) =
      [(64037, 2), (64038, 2), (64039, 2)])

/-- Fully split scalar CSR row 144314, above 804091. -/
theorem row_144314 : ordinaryPi (FullData.A.row (144314 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804091) := ⟨Elkies28.K28Z016.datum623.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144314 : Fin 149155) 804091
    Elkies28.K28Z016.datum623.translatedRoot Elkies28.K28Z016.datum624.translatedRoot Elkies28.K28Z016.datum625.translatedRoot
    Elkies28.K28Z016.datum623.exponent Elkies28.K28Z016.datum624.exponent Elkies28.K28Z016.datum625.exponent
    Elkies28.K28Z016.datum623.root Elkies28.K28Z016.datum624.root Elkies28.K28Z016.datum625.root
    64040 64041 64042
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum623 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum623 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum623 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum624 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum624 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum624 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum625 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum625 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum625 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64042, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144314) =
      [(64040, 2), (64041, 2), (64042, 2)])

/-- Fully split scalar CSR row 144315, above 804367. -/
theorem row_144315 : ordinaryPi (FullData.A.row (144315 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804367) := ⟨Elkies28.K28Z016.datum636.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144315 : Fin 149155) 804367
    Elkies28.K28Z016.datum636.translatedRoot Elkies28.K28Z016.datum637.translatedRoot Elkies28.K28Z016.datum638.translatedRoot
    Elkies28.K28Z016.datum636.exponent Elkies28.K28Z016.datum637.exponent Elkies28.K28Z016.datum638.exponent
    Elkies28.K28Z016.datum636.root Elkies28.K28Z016.datum637.root Elkies28.K28Z016.datum638.root
    64053 64054 64055
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum636 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum636 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum636 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum637 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum637 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum637 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum638 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum638 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum638 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64055, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144315) =
      [(64053, 2), (64054, 2), (64055, 2)])

/-- Fully split scalar CSR row 144316, above 804443. -/
theorem row_144316 : ordinaryPi (FullData.A.row (144316 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804443) := ⟨Elkies28.K28Z016.datum642.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144316 : Fin 149155) 804443
    Elkies28.K28Z016.datum642.translatedRoot Elkies28.K28Z016.datum643.translatedRoot Elkies28.K28Z016.datum644.translatedRoot
    Elkies28.K28Z016.datum642.exponent Elkies28.K28Z016.datum643.exponent Elkies28.K28Z016.datum644.exponent
    Elkies28.K28Z016.datum642.root Elkies28.K28Z016.datum643.root Elkies28.K28Z016.datum644.root
    64059 64060 64061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum642 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum642 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum642 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum643 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum643 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum643 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum644 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum644 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum644 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144316) =
      [(64059, 2), (64060, 2), (64061, 2)])

/-- Fully split scalar CSR row 144317, above 804449. -/
theorem row_144317 : ordinaryPi (FullData.A.row (144317 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804449) := ⟨Elkies28.K28Z016.datum645.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144317 : Fin 149155) 804449
    Elkies28.K28Z016.datum645.translatedRoot Elkies28.K28Z016.datum646.translatedRoot Elkies28.K28Z016.datum647.translatedRoot
    Elkies28.K28Z016.datum645.exponent Elkies28.K28Z016.datum646.exponent Elkies28.K28Z016.datum647.exponent
    Elkies28.K28Z016.datum645.root Elkies28.K28Z016.datum646.root Elkies28.K28Z016.datum647.root
    64062 64063 64064
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum645 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum645 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum645 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum646 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum646 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum646 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum647 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum647 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum647 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64064, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144317) =
      [(64062, 2), (64063, 2), (64064, 2)])

/-- Fully split scalar CSR row 144318, above 804497. -/
theorem row_144318 : ordinaryPi (FullData.A.row (144318 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804497) := ⟨Elkies28.K28Z016.datum648.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144318 : Fin 149155) 804497
    Elkies28.K28Z016.datum648.translatedRoot Elkies28.K28Z016.datum649.translatedRoot Elkies28.K28Z016.datum650.translatedRoot
    Elkies28.K28Z016.datum648.exponent Elkies28.K28Z016.datum649.exponent Elkies28.K28Z016.datum650.exponent
    Elkies28.K28Z016.datum648.root Elkies28.K28Z016.datum649.root Elkies28.K28Z016.datum650.root
    64065 64066 64067
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum648 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum648 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum648 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum649 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum649 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum649 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum650 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum650 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum650 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64067, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144318) =
      [(64065, 2), (64066, 2), (64067, 2)])

/-- Fully split scalar CSR row 144319, above 804523. -/
theorem row_144319 : ordinaryPi (FullData.A.row (144319 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804523) := ⟨Elkies28.K28Z016.datum653.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144319 : Fin 149155) 804523
    Elkies28.K28Z016.datum653.translatedRoot Elkies28.K28Z016.datum654.translatedRoot Elkies28.K28Z016.datum655.translatedRoot
    Elkies28.K28Z016.datum653.exponent Elkies28.K28Z016.datum654.exponent Elkies28.K28Z016.datum655.exponent
    Elkies28.K28Z016.datum653.root Elkies28.K28Z016.datum654.root Elkies28.K28Z016.datum655.root
    64070 64071 64072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum653 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum653 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum653 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum654 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum654 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum654 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum655 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum655 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum655 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144319) =
      [(64070, 2), (64071, 2), (64072, 2)])

/-- Fully split scalar CSR row 144320, above 804553. -/
theorem row_144320 : ordinaryPi (FullData.A.row (144320 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804553) := ⟨Elkies28.K28Z016.datum657.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144320 : Fin 149155) 804553
    Elkies28.K28Z016.datum657.translatedRoot Elkies28.K28Z016.datum658.translatedRoot Elkies28.K28Z016.datum659.translatedRoot
    Elkies28.K28Z016.datum657.exponent Elkies28.K28Z016.datum658.exponent Elkies28.K28Z016.datum659.exponent
    Elkies28.K28Z016.datum657.root Elkies28.K28Z016.datum658.root Elkies28.K28Z016.datum659.root
    64074 64075 64076
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum657 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum657 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum657 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum658 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum658 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum658 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum659 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum659 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum659 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64076, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144320) =
      [(64074, 2), (64075, 2), (64076, 2)])

/-- Fully split scalar CSR row 144321, above 804581. -/
theorem row_144321 : ordinaryPi (FullData.A.row (144321 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804581) := ⟨Elkies28.K28Z016.datum661.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144321 : Fin 149155) 804581
    Elkies28.K28Z016.datum661.translatedRoot Elkies28.K28Z016.datum662.translatedRoot Elkies28.K28Z016.datum663.translatedRoot
    Elkies28.K28Z016.datum661.exponent Elkies28.K28Z016.datum662.exponent Elkies28.K28Z016.datum663.exponent
    Elkies28.K28Z016.datum661.root Elkies28.K28Z016.datum662.root Elkies28.K28Z016.datum663.root
    64078 64079 64080
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum661 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum661 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum661 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum662 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum662 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum662 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum663 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum663 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum663 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64080, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144321) =
      [(64078, 2), (64079, 2), (64080, 2)])

/-- Fully split scalar CSR row 144322, above 804613. -/
theorem row_144322 : ordinaryPi (FullData.A.row (144322 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804613) := ⟨Elkies28.K28Z016.datum665.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144322 : Fin 149155) 804613
    Elkies28.K28Z016.datum665.translatedRoot Elkies28.K28Z016.datum666.translatedRoot Elkies28.K28Z016.datum667.translatedRoot
    Elkies28.K28Z016.datum665.exponent Elkies28.K28Z016.datum666.exponent Elkies28.K28Z016.datum667.exponent
    Elkies28.K28Z016.datum665.root Elkies28.K28Z016.datum666.root Elkies28.K28Z016.datum667.root
    64082 64083 64084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum665 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum665 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum665 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum666 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum666 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum666 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum667 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum667 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum667 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144322) =
      [(64082, 2), (64083, 2), (64084, 2)])

/-- Fully split scalar CSR row 144323, above 804703. -/
theorem row_144323 : ordinaryPi (FullData.A.row (144323 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804703) := ⟨Elkies28.K28Z016.datum671.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144323 : Fin 149155) 804703
    Elkies28.K28Z016.datum671.translatedRoot Elkies28.K28Z016.datum672.translatedRoot Elkies28.K28Z016.datum673.translatedRoot
    Elkies28.K28Z016.datum671.exponent Elkies28.K28Z016.datum672.exponent Elkies28.K28Z016.datum673.exponent
    Elkies28.K28Z016.datum671.root Elkies28.K28Z016.datum672.root Elkies28.K28Z016.datum673.root
    64088 64089 64090
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum671 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum671 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum671 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum672 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum672 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum672 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum673 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum673 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum673 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64090, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144323) =
      [(64088, 2), (64089, 2), (64090, 2)])

/-- Fully split scalar CSR row 144324, above 804743. -/
theorem row_144324 : ordinaryPi (FullData.A.row (144324 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804743) := ⟨Elkies28.K28Z016.datum675.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144324 : Fin 149155) 804743
    Elkies28.K28Z016.datum675.translatedRoot Elkies28.K28Z016.datum676.translatedRoot Elkies28.K28Z016.datum677.translatedRoot
    Elkies28.K28Z016.datum675.exponent Elkies28.K28Z016.datum676.exponent Elkies28.K28Z016.datum677.exponent
    Elkies28.K28Z016.datum675.root Elkies28.K28Z016.datum676.root Elkies28.K28Z016.datum677.root
    64092 64093 64094
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum675 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum675 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum675 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum676 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum676 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum676 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum677 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum677 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum677 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64094, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144324) =
      [(64092, 2), (64093, 2), (64094, 2)])

/-- Fully split scalar CSR row 144325, above 804943. -/
theorem row_144325 : ordinaryPi (FullData.A.row (144325 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804943) := ⟨Elkies28.K28Z016.datum688.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144325 : Fin 149155) 804943
    Elkies28.K28Z016.datum688.translatedRoot Elkies28.K28Z016.datum689.translatedRoot Elkies28.K28Z016.datum690.translatedRoot
    Elkies28.K28Z016.datum688.exponent Elkies28.K28Z016.datum689.exponent Elkies28.K28Z016.datum690.exponent
    Elkies28.K28Z016.datum688.root Elkies28.K28Z016.datum689.root Elkies28.K28Z016.datum690.root
    64105 64106 64107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum688 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum688 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum688 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum689 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum689 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum689 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum690 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum690 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum690 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144325) =
      [(64105, 2), (64106, 2), (64107, 2)])

/-- Fully split scalar CSR row 144326, above 804983. -/
theorem row_144326 : ordinaryPi (FullData.A.row (144326 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804983) := ⟨Elkies28.K28Z016.datum691.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144326 : Fin 149155) 804983
    Elkies28.K28Z016.datum691.translatedRoot Elkies28.K28Z016.datum692.translatedRoot Elkies28.K28Z016.datum693.translatedRoot
    Elkies28.K28Z016.datum691.exponent Elkies28.K28Z016.datum692.exponent Elkies28.K28Z016.datum693.exponent
    Elkies28.K28Z016.datum691.root Elkies28.K28Z016.datum692.root Elkies28.K28Z016.datum693.root
    64108 64109 64110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum691 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum691 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum691 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum692 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum692 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum692 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum693 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum693 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum693 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144326) =
      [(64108, 2), (64109, 2), (64110, 2)])

/-- Fully split scalar CSR row 144327, above 804997. -/
theorem row_144327 : ordinaryPi (FullData.A.row (144327 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 804997) := ⟨Elkies28.K28Z016.datum695.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144327 : Fin 149155) 804997
    Elkies28.K28Z016.datum695.translatedRoot Elkies28.K28Z016.datum696.translatedRoot Elkies28.K28Z016.datum697.translatedRoot
    Elkies28.K28Z016.datum695.exponent Elkies28.K28Z016.datum696.exponent Elkies28.K28Z016.datum697.exponent
    Elkies28.K28Z016.datum695.root Elkies28.K28Z016.datum696.root Elkies28.K28Z016.datum697.root
    64112 64113 64114
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum695 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum695 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum695 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum696 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum696 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum696 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum697 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum697 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum697 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64114, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144327) =
      [(64112, 2), (64113, 2), (64114, 2)])

/-- Fully split scalar CSR row 144328, above 805019. -/
theorem row_144328 : ordinaryPi (FullData.A.row (144328 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 805019) := ⟨Elkies28.K28Z016.datum698.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144328 : Fin 149155) 805019
    Elkies28.K28Z016.datum698.translatedRoot Elkies28.K28Z016.datum699.translatedRoot Elkies28.K28Z016.datum700.translatedRoot
    Elkies28.K28Z016.datum698.exponent Elkies28.K28Z016.datum699.exponent Elkies28.K28Z016.datum700.exponent
    Elkies28.K28Z016.datum698.root Elkies28.K28Z016.datum699.root Elkies28.K28Z016.datum700.root
    64115 64116 64117
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum698 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum698 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum698 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum699 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum699 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum699 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum700 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum700 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum700 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64117, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144328) =
      [(64115, 2), (64116, 2), (64117, 2)])

/-- Fully split scalar CSR row 144329, above 805027. -/
theorem row_144329 : ordinaryPi (FullData.A.row (144329 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 805027) := ⟨Elkies28.K28Z016.datum701.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144329 : Fin 149155) 805027
    Elkies28.K28Z016.datum701.translatedRoot Elkies28.K28Z016.datum702.translatedRoot Elkies28.K28Z016.datum703.translatedRoot
    Elkies28.K28Z016.datum701.exponent Elkies28.K28Z016.datum702.exponent Elkies28.K28Z016.datum703.exponent
    Elkies28.K28Z016.datum701.root Elkies28.K28Z016.datum702.root Elkies28.K28Z016.datum703.root
    64118 64119 64120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum701 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum701 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum701 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum702 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum702 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum702 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum703 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum703 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum703 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144329) =
      [(64118, 2), (64119, 2), (64120, 2)])

/-- Fully split scalar CSR row 144330, above 805033. -/
theorem row_144330 : ordinaryPi (FullData.A.row (144330 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 805033) := ⟨Elkies28.K28Z016.datum704.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144330 : Fin 149155) 805033
    Elkies28.K28Z016.datum704.translatedRoot Elkies28.K28Z016.datum705.translatedRoot Elkies28.K28Z016.datum706.translatedRoot
    Elkies28.K28Z016.datum704.exponent Elkies28.K28Z016.datum705.exponent Elkies28.K28Z016.datum706.exponent
    Elkies28.K28Z016.datum704.root Elkies28.K28Z016.datum705.root Elkies28.K28Z016.datum706.root
    64121 64122 64123
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum704 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum704 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum704 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum705 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum705 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum705 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum706 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum706 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum706 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64123, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144330) =
      [(64121, 2), (64122, 2), (64123, 2)])

/-- Fully split scalar CSR row 144331, above 805109. -/
theorem row_144331 : ordinaryPi (FullData.A.row (144331 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 805109) := ⟨Elkies28.K28Z016.datum712.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144331 : Fin 149155) 805109
    Elkies28.K28Z016.datum712.translatedRoot Elkies28.K28Z016.datum713.translatedRoot Elkies28.K28Z016.datum714.translatedRoot
    Elkies28.K28Z016.datum712.exponent Elkies28.K28Z016.datum713.exponent Elkies28.K28Z016.datum714.exponent
    Elkies28.K28Z016.datum712.root Elkies28.K28Z016.datum713.root Elkies28.K28Z016.datum714.root
    64129 64130 64131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum712 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum712 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum712 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum713 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum713 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum713 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum714 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum714 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum714 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144331) =
      [(64129, 2), (64130, 2), (64131, 2)])

/-- Fully split scalar CSR row 144332, above 805177. -/
theorem row_144332 : ordinaryPi (FullData.A.row (144332 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 805177) := ⟨Elkies28.K28Z016.datum718.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144332 : Fin 149155) 805177
    Elkies28.K28Z016.datum718.translatedRoot Elkies28.K28Z016.datum719.translatedRoot Elkies28.K28Z016.datum720.translatedRoot
    Elkies28.K28Z016.datum718.exponent Elkies28.K28Z016.datum719.exponent Elkies28.K28Z016.datum720.exponent
    Elkies28.K28Z016.datum718.root Elkies28.K28Z016.datum719.root Elkies28.K28Z016.datum720.root
    64135 64136 64137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum718 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum718 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum718 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum719 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum719 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum719 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum720 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum720 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum720 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144332) =
      [(64135, 2), (64136, 2), (64137, 2)])

/-- Fully split scalar CSR row 144333, above 805241. -/
theorem row_144333 : ordinaryPi (FullData.A.row (144333 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 805241) := ⟨Elkies28.K28Z016.datum722.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144333 : Fin 149155) 805241
    Elkies28.K28Z016.datum722.translatedRoot Elkies28.K28Z016.datum723.translatedRoot Elkies28.K28Z016.datum724.translatedRoot
    Elkies28.K28Z016.datum722.exponent Elkies28.K28Z016.datum723.exponent Elkies28.K28Z016.datum724.exponent
    Elkies28.K28Z016.datum722.root Elkies28.K28Z016.datum723.root Elkies28.K28Z016.datum724.root
    64139 64140 64141
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum722 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum722 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum722 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum723 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum723 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum723 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum724 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum724 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum724 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64141, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144333) =
      [(64139, 2), (64140, 2), (64141, 2)])

/-- Fully split scalar CSR row 144334, above 805249. -/
theorem row_144334 : ordinaryPi (FullData.A.row (144334 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 805249) := ⟨Elkies28.K28Z016.datum725.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144334 : Fin 149155) 805249
    Elkies28.K28Z016.datum725.translatedRoot Elkies28.K28Z016.datum726.translatedRoot Elkies28.K28Z016.datum727.translatedRoot
    Elkies28.K28Z016.datum725.exponent Elkies28.K28Z016.datum726.exponent Elkies28.K28Z016.datum727.exponent
    Elkies28.K28Z016.datum725.root Elkies28.K28Z016.datum726.root Elkies28.K28Z016.datum727.root
    64142 64143 64144
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum725 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum725 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum725 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum726 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum726 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum726 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum727 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum727 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum727 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64144, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144334) =
      [(64142, 2), (64143, 2), (64144, 2)])

/-- Fully split scalar CSR row 144335, above 805403. -/
theorem row_144335 : ordinaryPi (FullData.A.row (144335 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 805403) := ⟨Elkies28.K28Z016.datum736.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144335 : Fin 149155) 805403
    Elkies28.K28Z016.datum736.translatedRoot Elkies28.K28Z016.datum737.translatedRoot Elkies28.K28Z016.datum738.translatedRoot
    Elkies28.K28Z016.datum736.exponent Elkies28.K28Z016.datum737.exponent Elkies28.K28Z016.datum738.exponent
    Elkies28.K28Z016.datum736.root Elkies28.K28Z016.datum737.root Elkies28.K28Z016.datum738.root
    64153 64154 64155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum736 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum736 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum736 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum737 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum737 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum737 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum738 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum738 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum738 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144335) =
      [(64153, 2), (64154, 2), (64155, 2)])

/-- Fully split scalar CSR row 144336, above 805499. -/
theorem row_144336 : ordinaryPi (FullData.A.row (144336 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 805499) := ⟨Elkies28.K28Z016.datum740.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144336 : Fin 149155) 805499
    Elkies28.K28Z016.datum740.translatedRoot Elkies28.K28Z016.datum741.translatedRoot Elkies28.K28Z016.datum742.translatedRoot
    Elkies28.K28Z016.datum740.exponent Elkies28.K28Z016.datum741.exponent Elkies28.K28Z016.datum742.exponent
    Elkies28.K28Z016.datum740.root Elkies28.K28Z016.datum741.root Elkies28.K28Z016.datum742.root
    64157 64158 64159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum740 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum740 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum740 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum741 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum741 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum741 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum742 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum742 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum742 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144336) =
      [(64157, 2), (64158, 2), (64159, 2)])

/-- Fully split scalar CSR row 144337, above 805573. -/
theorem row_144337 : ordinaryPi (FullData.A.row (144337 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 805573) := ⟨Elkies28.K28Z016.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144337 : Fin 149155) 805573
    Elkies28.K28Z016.datum746.translatedRoot Elkies28.K28Z016.datum747.translatedRoot Elkies28.K28Z016.datum748.translatedRoot
    Elkies28.K28Z016.datum746.exponent Elkies28.K28Z016.datum747.exponent Elkies28.K28Z016.datum748.exponent
    Elkies28.K28Z016.datum746.root Elkies28.K28Z016.datum747.root Elkies28.K28Z016.datum748.root
    64163 64164 64165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum746 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum746 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum746 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum747 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum747 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum747 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum748 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum748 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum748 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144337) =
      [(64163, 2), (64164, 2), (64165, 2)])

/-- Fully split scalar CSR row 144338, above 805687. -/
theorem row_144338 : ordinaryPi (FullData.A.row (144338 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 805687) := ⟨Elkies28.K28Z016.datum752.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144338 : Fin 149155) 805687
    Elkies28.K28Z016.datum752.translatedRoot Elkies28.K28Z016.datum753.translatedRoot Elkies28.K28Z016.datum754.translatedRoot
    Elkies28.K28Z016.datum752.exponent Elkies28.K28Z016.datum753.exponent Elkies28.K28Z016.datum754.exponent
    Elkies28.K28Z016.datum752.root Elkies28.K28Z016.datum753.root Elkies28.K28Z016.datum754.root
    64169 64170 64171
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum752 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum752 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum752 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum753 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum753 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum753 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum754 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum754 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum754 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64171, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144338) =
      [(64169, 2), (64170, 2), (64171, 2)])

/-- Fully split scalar CSR row 144339, above 805799. -/
theorem row_144339 : ordinaryPi (FullData.A.row (144339 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 805799) := ⟨Elkies28.K28Z016.datum760.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144339 : Fin 149155) 805799
    Elkies28.K28Z016.datum760.translatedRoot Elkies28.K28Z016.datum761.translatedRoot Elkies28.K28Z016.datum762.translatedRoot
    Elkies28.K28Z016.datum760.exponent Elkies28.K28Z016.datum761.exponent Elkies28.K28Z016.datum762.exponent
    Elkies28.K28Z016.datum760.root Elkies28.K28Z016.datum761.root Elkies28.K28Z016.datum762.root
    64177 64178 64179
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum760 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum760 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum760 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum761 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum761 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum761 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum762 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum762 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum762 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64179, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144339) =
      [(64177, 2), (64178, 2), (64179, 2)])

/-- Fully split scalar CSR row 144340, above 805877. -/
theorem row_144340 : ordinaryPi (FullData.A.row (144340 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 805877) := ⟨Elkies28.K28Z016.datum768.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144340 : Fin 149155) 805877
    Elkies28.K28Z016.datum768.translatedRoot Elkies28.K28Z016.datum769.translatedRoot Elkies28.K28Z016.datum770.translatedRoot
    Elkies28.K28Z016.datum768.exponent Elkies28.K28Z016.datum769.exponent Elkies28.K28Z016.datum770.exponent
    Elkies28.K28Z016.datum768.root Elkies28.K28Z016.datum769.root Elkies28.K28Z016.datum770.root
    64185 64186 64187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum768 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum768 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum768 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum769 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum769 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum769 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum770 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum770 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum770 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144340) =
      [(64185, 2), (64186, 2), (64187, 2)])

/-- Fully split scalar CSR row 144341, above 805967. -/
theorem row_144341 : ordinaryPi (FullData.A.row (144341 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 805967) := ⟨Elkies28.K28Z016.datum773.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144341 : Fin 149155) 805967
    Elkies28.K28Z016.datum773.translatedRoot Elkies28.K28Z016.datum774.translatedRoot Elkies28.K28Z016.datum775.translatedRoot
    Elkies28.K28Z016.datum773.exponent Elkies28.K28Z016.datum774.exponent Elkies28.K28Z016.datum775.exponent
    Elkies28.K28Z016.datum773.root Elkies28.K28Z016.datum774.root Elkies28.K28Z016.datum775.root
    64190 64191 64192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum773 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum773 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum773 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum774 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum774 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum774 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum775 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum775 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum775 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144341) =
      [(64190, 2), (64191, 2), (64192, 2)])

/-- Fully split scalar CSR row 144342, above 806023. -/
theorem row_144342 : ordinaryPi (FullData.A.row (144342 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 806023) := ⟨Elkies28.K28Z016.datum778.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144342 : Fin 149155) 806023
    Elkies28.K28Z016.datum778.translatedRoot Elkies28.K28Z016.datum779.translatedRoot Elkies28.K28Z016.datum780.translatedRoot
    Elkies28.K28Z016.datum778.exponent Elkies28.K28Z016.datum779.exponent Elkies28.K28Z016.datum780.exponent
    Elkies28.K28Z016.datum778.root Elkies28.K28Z016.datum779.root Elkies28.K28Z016.datum780.root
    64195 64196 64197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum778 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum778 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum778 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum779 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum779 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum779 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum780 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum780 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum780 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144342) =
      [(64195, 2), (64196, 2), (64197, 2)])

/-- Fully split scalar CSR row 144343, above 806027. -/
theorem row_144343 : ordinaryPi (FullData.A.row (144343 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 806027) := ⟨Elkies28.K28Z016.datum781.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144343 : Fin 149155) 806027
    Elkies28.K28Z016.datum781.translatedRoot Elkies28.K28Z016.datum782.translatedRoot Elkies28.K28Z016.datum783.translatedRoot
    Elkies28.K28Z016.datum781.exponent Elkies28.K28Z016.datum782.exponent Elkies28.K28Z016.datum783.exponent
    Elkies28.K28Z016.datum781.root Elkies28.K28Z016.datum782.root Elkies28.K28Z016.datum783.root
    64198 64199 64200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum781 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum781 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum781 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum782 ∈ Elkies28.K28C320.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum782 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum782 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum783 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum783 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum783 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144343) =
      [(64198, 2), (64199, 2), (64200, 2)])

/-- Fully split scalar CSR row 144344, above 806051. -/
theorem row_144344 : ordinaryPi (FullData.A.row (144344 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 806051) := ⟨Elkies28.K28Z016.datum784.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144344 : Fin 149155) 806051
    Elkies28.K28Z016.datum784.translatedRoot Elkies28.K28Z016.datum785.translatedRoot Elkies28.K28Z016.datum786.translatedRoot
    Elkies28.K28Z016.datum784.exponent Elkies28.K28Z016.datum785.exponent Elkies28.K28Z016.datum786.exponent
    Elkies28.K28Z016.datum784.root Elkies28.K28Z016.datum785.root Elkies28.K28Z016.datum786.root
    64201 64202 64203
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum784 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum784 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum784 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum785 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum785 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum785 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum786 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum786 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum786 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64203, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144344) =
      [(64201, 2), (64202, 2), (64203, 2)])

/-- Fully split scalar CSR row 144345, above 806137. -/
theorem row_144345 : ordinaryPi (FullData.A.row (144345 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 806137) := ⟨Elkies28.K28Z016.datum791.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144345 : Fin 149155) 806137
    Elkies28.K28Z016.datum791.translatedRoot Elkies28.K28Z016.datum792.translatedRoot Elkies28.K28Z016.datum793.translatedRoot
    Elkies28.K28Z016.datum791.exponent Elkies28.K28Z016.datum792.exponent Elkies28.K28Z016.datum793.exponent
    Elkies28.K28Z016.datum791.root Elkies28.K28Z016.datum792.root Elkies28.K28Z016.datum793.root
    64208 64209 64210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum791 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum791 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum791 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum792 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum792 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum792 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum793 ∈ Elkies28.K28C321.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum793 ∈ Elkies28.K28T00N040.rawData := by
        rw [Elkies28.K28T00N040.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum793 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨64210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144345) =
      [(64208, 2), (64209, 2), (64210, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
