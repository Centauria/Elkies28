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
/-- Fully split scalar CSR row 141046, above 536989. -/
theorem row_141046 : ordinaryPi (FullData.A.row (141046 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536989) := ⟨Elkies28.K28Q067.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141046 : Fin 149155) 536989
    Elkies28.K28Q067.datum034.translatedRoot Elkies28.K28Q067.datum035.translatedRoot Elkies28.K28Q067.datum036.translatedRoot
    Elkies28.K28Q067.datum034.exponent Elkies28.K28Q067.datum035.exponent Elkies28.K28Q067.datum036.exponent
    Elkies28.K28Q067.datum034.root Elkies28.K28Q067.datum035.root Elkies28.K28Q067.datum036.root
    44251 44252 44253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum034 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum034 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum034 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum035 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum035 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum035 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum036 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum036 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum036 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141046) =
      [(44251, 2), (44252, 2), (44253, 2)])

/-- Fully split scalar CSR row 141047, above 537029. -/
theorem row_141047 : ordinaryPi (FullData.A.row (141047 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537029) := ⟨Elkies28.K28Q067.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141047 : Fin 149155) 537029
    Elkies28.K28Q067.datum040.translatedRoot Elkies28.K28Q067.datum041.translatedRoot Elkies28.K28Q067.datum042.translatedRoot
    Elkies28.K28Q067.datum040.exponent Elkies28.K28Q067.datum041.exponent Elkies28.K28Q067.datum042.exponent
    Elkies28.K28Q067.datum040.root Elkies28.K28Q067.datum041.root Elkies28.K28Q067.datum042.root
    44257 44258 44259
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum040 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum040 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum040 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum041 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum041 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum042 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum042 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44259, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141047) =
      [(44257, 2), (44258, 2), (44259, 2)])

/-- Fully split scalar CSR row 141048, above 537079. -/
theorem row_141048 : ordinaryPi (FullData.A.row (141048 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537079) := ⟨Elkies28.K28Q067.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141048 : Fin 149155) 537079
    Elkies28.K28Q067.datum044.translatedRoot Elkies28.K28Q067.datum045.translatedRoot Elkies28.K28Q067.datum046.translatedRoot
    Elkies28.K28Q067.datum044.exponent Elkies28.K28Q067.datum045.exponent Elkies28.K28Q067.datum046.exponent
    Elkies28.K28Q067.datum044.root Elkies28.K28Q067.datum045.root Elkies28.K28Q067.datum046.root
    44261 44262 44263
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum044 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum044 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum044 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum045 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum045 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum045 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum046 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum046 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum046 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44263, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141048) =
      [(44261, 2), (44262, 2), (44263, 2)])

/-- Fully split scalar CSR row 141049, above 537091. -/
theorem row_141049 : ordinaryPi (FullData.A.row (141049 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537091) := ⟨Elkies28.K28Q067.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141049 : Fin 149155) 537091
    Elkies28.K28Q067.datum047.translatedRoot Elkies28.K28Q067.datum048.translatedRoot Elkies28.K28Q067.datum049.translatedRoot
    Elkies28.K28Q067.datum047.exponent Elkies28.K28Q067.datum048.exponent Elkies28.K28Q067.datum049.exponent
    Elkies28.K28Q067.datum047.root Elkies28.K28Q067.datum048.root Elkies28.K28Q067.datum049.root
    44264 44265 44266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum047 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum047 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum047 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum048 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum048 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum048 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum049 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum049 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum049 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141049) =
      [(44264, 2), (44265, 2), (44266, 2)])

/-- Fully split scalar CSR row 141050, above 537133. -/
theorem row_141050 : ordinaryPi (FullData.A.row (141050 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537133) := ⟨Elkies28.K28Q067.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141050 : Fin 149155) 537133
    Elkies28.K28Q067.datum050.translatedRoot Elkies28.K28Q067.datum051.translatedRoot Elkies28.K28Q067.datum052.translatedRoot
    Elkies28.K28Q067.datum050.exponent Elkies28.K28Q067.datum051.exponent Elkies28.K28Q067.datum052.exponent
    Elkies28.K28Q067.datum050.root Elkies28.K28Q067.datum051.root Elkies28.K28Q067.datum052.root
    44267 44268 44269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum050 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum050 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum050 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum051 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum051 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum051 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum052 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum052 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum052 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141050) =
      [(44267, 2), (44268, 2), (44269, 2)])

/-- Fully split scalar CSR row 141051, above 537169. -/
theorem row_141051 : ordinaryPi (FullData.A.row (141051 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537169) := ⟨Elkies28.K28Q067.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141051 : Fin 149155) 537169
    Elkies28.K28Q067.datum055.translatedRoot Elkies28.K28Q067.datum056.translatedRoot Elkies28.K28Q067.datum057.translatedRoot
    Elkies28.K28Q067.datum055.exponent Elkies28.K28Q067.datum056.exponent Elkies28.K28Q067.datum057.exponent
    Elkies28.K28Q067.datum055.root Elkies28.K28Q067.datum056.root Elkies28.K28Q067.datum057.root
    44272 44273 44274
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum055 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum055 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum055 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum056 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum056 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum056 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum057 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum057 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum057 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44274, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141051) =
      [(44272, 2), (44273, 2), (44274, 2)])

/-- Fully split scalar CSR row 141052, above 537181. -/
theorem row_141052 : ordinaryPi (FullData.A.row (141052 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537181) := ⟨Elkies28.K28Q067.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141052 : Fin 149155) 537181
    Elkies28.K28Q067.datum058.translatedRoot Elkies28.K28Q067.datum059.translatedRoot Elkies28.K28Q067.datum060.translatedRoot
    Elkies28.K28Q067.datum058.exponent Elkies28.K28Q067.datum059.exponent Elkies28.K28Q067.datum060.exponent
    Elkies28.K28Q067.datum058.root Elkies28.K28Q067.datum059.root Elkies28.K28Q067.datum060.root
    44275 44276 44277
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum058 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum058 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum058 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum059 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum059 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum059 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum060 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum060 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum060 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44277, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141052) =
      [(44275, 2), (44276, 2), (44277, 2)])

/-- Fully split scalar CSR row 141053, above 537197. -/
theorem row_141053 : ordinaryPi (FullData.A.row (141053 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537197) := ⟨Elkies28.K28Q067.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141053 : Fin 149155) 537197
    Elkies28.K28Q067.datum061.translatedRoot Elkies28.K28Q067.datum062.translatedRoot Elkies28.K28Q067.datum063.translatedRoot
    Elkies28.K28Q067.datum061.exponent Elkies28.K28Q067.datum062.exponent Elkies28.K28Q067.datum063.exponent
    Elkies28.K28Q067.datum061.root Elkies28.K28Q067.datum062.root Elkies28.K28Q067.datum063.root
    44278 44279 44280
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum061 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum061 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum061 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum062 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum062 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum062 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum063 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum063 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum063 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44280, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141053) =
      [(44278, 2), (44279, 2), (44280, 2)])

/-- Fully split scalar CSR row 141054, above 537241. -/
theorem row_141054 : ordinaryPi (FullData.A.row (141054 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537241) := ⟨Elkies28.K28Q067.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141054 : Fin 149155) 537241
    Elkies28.K28Q067.datum065.translatedRoot Elkies28.K28Q067.datum066.translatedRoot Elkies28.K28Q067.datum067.translatedRoot
    Elkies28.K28Q067.datum065.exponent Elkies28.K28Q067.datum066.exponent Elkies28.K28Q067.datum067.exponent
    Elkies28.K28Q067.datum065.root Elkies28.K28Q067.datum066.root Elkies28.K28Q067.datum067.root
    44282 44283 44284
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum065 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum065 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum065 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum066 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum066 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum067 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum067 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44284, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141054) =
      [(44282, 2), (44283, 2), (44284, 2)])

/-- Fully split scalar CSR row 141055, above 537269. -/
theorem row_141055 : ordinaryPi (FullData.A.row (141055 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537269) := ⟨Elkies28.K28Q067.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141055 : Fin 149155) 537269
    Elkies28.K28Q067.datum068.translatedRoot Elkies28.K28Q067.datum069.translatedRoot Elkies28.K28Q067.datum070.translatedRoot
    Elkies28.K28Q067.datum068.exponent Elkies28.K28Q067.datum069.exponent Elkies28.K28Q067.datum070.exponent
    Elkies28.K28Q067.datum068.root Elkies28.K28Q067.datum069.root Elkies28.K28Q067.datum070.root
    44285 44286 44287
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum068 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum068 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum069 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum069 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum070 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum070 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum070 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44287, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141055) =
      [(44285, 2), (44286, 2), (44287, 2)])

/-- Fully split scalar CSR row 141056, above 537281. -/
theorem row_141056 : ordinaryPi (FullData.A.row (141056 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537281) := ⟨Elkies28.K28Q067.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141056 : Fin 149155) 537281
    Elkies28.K28Q067.datum071.translatedRoot Elkies28.K28Q067.datum072.translatedRoot Elkies28.K28Q067.datum073.translatedRoot
    Elkies28.K28Q067.datum071.exponent Elkies28.K28Q067.datum072.exponent Elkies28.K28Q067.datum073.exponent
    Elkies28.K28Q067.datum071.root Elkies28.K28Q067.datum072.root Elkies28.K28Q067.datum073.root
    44288 44289 44290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum071 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum071 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum071 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum072 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum072 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum072 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum073 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum073 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum073 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141056) =
      [(44288, 2), (44289, 2), (44290, 2)])

/-- Fully split scalar CSR row 141057, above 537307. -/
theorem row_141057 : ordinaryPi (FullData.A.row (141057 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537307) := ⟨Elkies28.K28Q067.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141057 : Fin 149155) 537307
    Elkies28.K28Q067.datum074.translatedRoot Elkies28.K28Q067.datum075.translatedRoot Elkies28.K28Q067.datum076.translatedRoot
    Elkies28.K28Q067.datum074.exponent Elkies28.K28Q067.datum075.exponent Elkies28.K28Q067.datum076.exponent
    Elkies28.K28Q067.datum074.root Elkies28.K28Q067.datum075.root Elkies28.K28Q067.datum076.root
    44291 44292 44293
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum074 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum074 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum074 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum075 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum075 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum075 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum076 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum076 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum076 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44293, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141057) =
      [(44291, 2), (44292, 2), (44293, 2)])

/-- Fully split scalar CSR row 141058, above 537569. -/
theorem row_141058 : ordinaryPi (FullData.A.row (141058 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537569) := ⟨Elkies28.K28Q067.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141058 : Fin 149155) 537569
    Elkies28.K28Q067.datum085.translatedRoot Elkies28.K28Q067.datum086.translatedRoot Elkies28.K28Q067.datum087.translatedRoot
    Elkies28.K28Q067.datum085.exponent Elkies28.K28Q067.datum086.exponent Elkies28.K28Q067.datum087.exponent
    Elkies28.K28Q067.datum085.root Elkies28.K28Q067.datum086.root Elkies28.K28Q067.datum087.root
    44302 44303 44304
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum085 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum085 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum086 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum086 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum086 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum087 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum087 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum087 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44304, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141058) =
      [(44302, 2), (44303, 2), (44304, 2)])

/-- Fully split scalar CSR row 141059, above 537673. -/
theorem row_141059 : ordinaryPi (FullData.A.row (141059 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537673) := ⟨Elkies28.K28Q067.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141059 : Fin 149155) 537673
    Elkies28.K28Q067.datum092.translatedRoot Elkies28.K28Q067.datum093.translatedRoot Elkies28.K28Q067.datum094.translatedRoot
    Elkies28.K28Q067.datum092.exponent Elkies28.K28Q067.datum093.exponent Elkies28.K28Q067.datum094.exponent
    Elkies28.K28Q067.datum092.root Elkies28.K28Q067.datum093.root Elkies28.K28Q067.datum094.root
    44309 44310 44311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum092 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum092 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum093 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum093 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum093 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum094 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum094 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum094 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141059) =
      [(44309, 2), (44310, 2), (44311, 2)])

/-- Fully split scalar CSR row 141060, above 537703. -/
theorem row_141060 : ordinaryPi (FullData.A.row (141060 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537703) := ⟨Elkies28.K28Q067.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141060 : Fin 149155) 537703
    Elkies28.K28Q067.datum096.translatedRoot Elkies28.K28Q067.datum097.translatedRoot Elkies28.K28Q067.datum098.translatedRoot
    Elkies28.K28Q067.datum096.exponent Elkies28.K28Q067.datum097.exponent Elkies28.K28Q067.datum098.exponent
    Elkies28.K28Q067.datum096.root Elkies28.K28Q067.datum097.root Elkies28.K28Q067.datum098.root
    44313 44314 44315
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum096 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum096 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum096 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum097 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum097 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum097 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum098 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum098 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum098 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44315, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141060) =
      [(44313, 2), (44314, 2), (44315, 2)])

/-- Fully split scalar CSR row 141061, above 537743. -/
theorem row_141061 : ordinaryPi (FullData.A.row (141061 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537743) := ⟨Elkies28.K28Q067.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141061 : Fin 149155) 537743
    Elkies28.K28Q067.datum100.translatedRoot Elkies28.K28Q067.datum101.translatedRoot Elkies28.K28Q067.datum102.translatedRoot
    Elkies28.K28Q067.datum100.exponent Elkies28.K28Q067.datum101.exponent Elkies28.K28Q067.datum102.exponent
    Elkies28.K28Q067.datum100.root Elkies28.K28Q067.datum101.root Elkies28.K28Q067.datum102.root
    44317 44318 44319
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum100 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum100 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum100 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum101 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum101 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum101 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum102 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum102 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum102 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44319, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141061) =
      [(44317, 2), (44318, 2), (44319, 2)])

/-- Fully split scalar CSR row 141062, above 537769. -/
theorem row_141062 : ordinaryPi (FullData.A.row (141062 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537769) := ⟨Elkies28.K28Q067.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141062 : Fin 149155) 537769
    Elkies28.K28Q067.datum104.translatedRoot Elkies28.K28Q067.datum105.translatedRoot Elkies28.K28Q067.datum106.translatedRoot
    Elkies28.K28Q067.datum104.exponent Elkies28.K28Q067.datum105.exponent Elkies28.K28Q067.datum106.exponent
    Elkies28.K28Q067.datum104.root Elkies28.K28Q067.datum105.root Elkies28.K28Q067.datum106.root
    44321 44322 44323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum104 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum104 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum104 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum105 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum105 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum106 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum106 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141062) =
      [(44321, 2), (44322, 2), (44323, 2)])

/-- Fully split scalar CSR row 141063, above 537781. -/
theorem row_141063 : ordinaryPi (FullData.A.row (141063 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537781) := ⟨Elkies28.K28Q067.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141063 : Fin 149155) 537781
    Elkies28.K28Q067.datum108.translatedRoot Elkies28.K28Q067.datum109.translatedRoot Elkies28.K28Q067.datum110.translatedRoot
    Elkies28.K28Q067.datum108.exponent Elkies28.K28Q067.datum109.exponent Elkies28.K28Q067.datum110.exponent
    Elkies28.K28Q067.datum108.root Elkies28.K28Q067.datum109.root Elkies28.K28Q067.datum110.root
    44325 44326 44327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum108 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum108 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum109 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum109 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum109 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum110 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum110 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum110 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141063) =
      [(44325, 2), (44326, 2), (44327, 2)])

/-- Fully split scalar CSR row 141064, above 537841. -/
theorem row_141064 : ordinaryPi (FullData.A.row (141064 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537841) := ⟨Elkies28.K28Q067.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141064 : Fin 149155) 537841
    Elkies28.K28Q067.datum112.translatedRoot Elkies28.K28Q067.datum113.translatedRoot Elkies28.K28Q067.datum114.translatedRoot
    Elkies28.K28Q067.datum112.exponent Elkies28.K28Q067.datum113.exponent Elkies28.K28Q067.datum114.exponent
    Elkies28.K28Q067.datum112.root Elkies28.K28Q067.datum113.root Elkies28.K28Q067.datum114.root
    44329 44330 44331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum112 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum112 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum112 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum113 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum113 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum113 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum114 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum114 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum114 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141064) =
      [(44329, 2), (44330, 2), (44331, 2)])

/-- Fully split scalar CSR row 141065, above 537883. -/
theorem row_141065 : ordinaryPi (FullData.A.row (141065 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537883) := ⟨Elkies28.K28Q067.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141065 : Fin 149155) 537883
    Elkies28.K28Q067.datum116.translatedRoot Elkies28.K28Q067.datum117.translatedRoot Elkies28.K28Q067.datum118.translatedRoot
    Elkies28.K28Q067.datum116.exponent Elkies28.K28Q067.datum117.exponent Elkies28.K28Q067.datum118.exponent
    Elkies28.K28Q067.datum116.root Elkies28.K28Q067.datum117.root Elkies28.K28Q067.datum118.root
    44333 44334 44335
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum116 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum116 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum116 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum117 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum117 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum117 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum118 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum118 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum118 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44335, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141065) =
      [(44333, 2), (44334, 2), (44335, 2)])

/-- Fully split scalar CSR row 141066, above 537913. -/
theorem row_141066 : ordinaryPi (FullData.A.row (141066 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 537913) := ⟨Elkies28.K28Q067.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141066 : Fin 149155) 537913
    Elkies28.K28Q067.datum120.translatedRoot Elkies28.K28Q067.datum121.translatedRoot Elkies28.K28Q067.datum122.translatedRoot
    Elkies28.K28Q067.datum120.exponent Elkies28.K28Q067.datum121.exponent Elkies28.K28Q067.datum122.exponent
    Elkies28.K28Q067.datum120.root Elkies28.K28Q067.datum121.root Elkies28.K28Q067.datum122.root
    44337 44338 44339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum120 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum120 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum121 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum121 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum121 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum122 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum122 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum122 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141066) =
      [(44337, 2), (44338, 2), (44339, 2)])

/-- Fully split scalar CSR row 141067, above 538001. -/
theorem row_141067 : ordinaryPi (FullData.A.row (141067 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 538001) := ⟨Elkies28.K28Q067.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141067 : Fin 149155) 538001
    Elkies28.K28Q067.datum125.translatedRoot Elkies28.K28Q067.datum126.translatedRoot Elkies28.K28Q067.datum127.translatedRoot
    Elkies28.K28Q067.datum125.exponent Elkies28.K28Q067.datum126.exponent Elkies28.K28Q067.datum127.exponent
    Elkies28.K28Q067.datum125.root Elkies28.K28Q067.datum126.root Elkies28.K28Q067.datum127.root
    44342 44343 44344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum125 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum125 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum125 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum126 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum126 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum126 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum127 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum127 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum127 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141067) =
      [(44342, 2), (44343, 2), (44344, 2)])

/-- Fully split scalar CSR row 141068, above 538259. -/
theorem row_141068 : ordinaryPi (FullData.A.row (141068 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 538259) := ⟨Elkies28.K28Q067.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141068 : Fin 149155) 538259
    Elkies28.K28Q067.datum137.translatedRoot Elkies28.K28Q067.datum138.translatedRoot Elkies28.K28Q067.datum139.translatedRoot
    Elkies28.K28Q067.datum137.exponent Elkies28.K28Q067.datum138.exponent Elkies28.K28Q067.datum139.exponent
    Elkies28.K28Q067.datum137.root Elkies28.K28Q067.datum138.root Elkies28.K28Q067.datum139.root
    44354 44355 44356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum137 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum137 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum137 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum138 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum138 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum138 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum139 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum139 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum139 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141068) =
      [(44354, 2), (44355, 2), (44356, 2)])

/-- Fully split scalar CSR row 141069, above 538267. -/
theorem row_141069 : ordinaryPi (FullData.A.row (141069 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 538267) := ⟨Elkies28.K28Q067.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141069 : Fin 149155) 538267
    Elkies28.K28Q067.datum140.translatedRoot Elkies28.K28Q067.datum141.translatedRoot Elkies28.K28Q067.datum142.translatedRoot
    Elkies28.K28Q067.datum140.exponent Elkies28.K28Q067.datum141.exponent Elkies28.K28Q067.datum142.exponent
    Elkies28.K28Q067.datum140.root Elkies28.K28Q067.datum141.root Elkies28.K28Q067.datum142.root
    44357 44358 44359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum140 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum140 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum140 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum141 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum141 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum141 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum142 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum142 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum142 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141069) =
      [(44357, 2), (44358, 2), (44359, 2)])

/-- Fully split scalar CSR row 141070, above 538297. -/
theorem row_141070 : ordinaryPi (FullData.A.row (141070 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 538297) := ⟨Elkies28.K28Q067.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141070 : Fin 149155) 538297
    Elkies28.K28Q067.datum143.translatedRoot Elkies28.K28Q067.datum144.translatedRoot Elkies28.K28Q067.datum145.translatedRoot
    Elkies28.K28Q067.datum143.exponent Elkies28.K28Q067.datum144.exponent Elkies28.K28Q067.datum145.exponent
    Elkies28.K28Q067.datum143.root Elkies28.K28Q067.datum144.root Elkies28.K28Q067.datum145.root
    44360 44361 44362
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum143 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum143 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum143 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum144 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum144 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum144 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum145 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum145 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum145 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44362, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141070) =
      [(44360, 2), (44361, 2), (44362, 2)])

/-- Fully split scalar CSR row 141071, above 538481. -/
theorem row_141071 : ordinaryPi (FullData.A.row (141071 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 538481) := ⟨Elkies28.K28Q067.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141071 : Fin 149155) 538481
    Elkies28.K28Q067.datum152.translatedRoot Elkies28.K28Q067.datum153.translatedRoot Elkies28.K28Q067.datum154.translatedRoot
    Elkies28.K28Q067.datum152.exponent Elkies28.K28Q067.datum153.exponent Elkies28.K28Q067.datum154.exponent
    Elkies28.K28Q067.datum152.root Elkies28.K28Q067.datum153.root Elkies28.K28Q067.datum154.root
    44369 44370 44371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum152 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum152 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum152 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum153 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum153 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum153 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum154 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum154 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum154 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141071) =
      [(44369, 2), (44370, 2), (44371, 2)])

/-- Fully split scalar CSR row 141072, above 538513. -/
theorem row_141072 : ordinaryPi (FullData.A.row (141072 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 538513) := ⟨Elkies28.K28Q067.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141072 : Fin 149155) 538513
    Elkies28.K28Q067.datum156.translatedRoot Elkies28.K28Q067.datum157.translatedRoot Elkies28.K28Q067.datum158.translatedRoot
    Elkies28.K28Q067.datum156.exponent Elkies28.K28Q067.datum157.exponent Elkies28.K28Q067.datum158.exponent
    Elkies28.K28Q067.datum156.root Elkies28.K28Q067.datum157.root Elkies28.K28Q067.datum158.root
    44373 44374 44375
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum156 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum156 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum156 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum157 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum157 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum157 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum158 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum158 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum158 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44375, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141072) =
      [(44373, 2), (44374, 2), (44375, 2)])

/-- Fully split scalar CSR row 141073, above 538519. -/
theorem row_141073 : ordinaryPi (FullData.A.row (141073 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 538519) := ⟨Elkies28.K28Q067.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141073 : Fin 149155) 538519
    Elkies28.K28Q067.datum159.translatedRoot Elkies28.K28Q067.datum160.translatedRoot Elkies28.K28Q067.datum161.translatedRoot
    Elkies28.K28Q067.datum159.exponent Elkies28.K28Q067.datum160.exponent Elkies28.K28Q067.datum161.exponent
    Elkies28.K28Q067.datum159.root Elkies28.K28Q067.datum160.root Elkies28.K28Q067.datum161.root
    44376 44377 44378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum159 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum159 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum159 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum160 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum160 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum161 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum161 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141073) =
      [(44376, 2), (44377, 2), (44378, 2)])

/-- Fully split scalar CSR row 141074, above 538649. -/
theorem row_141074 : ordinaryPi (FullData.A.row (141074 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 538649) := ⟨Elkies28.K28Q067.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141074 : Fin 149155) 538649
    Elkies28.K28Q067.datum168.translatedRoot Elkies28.K28Q067.datum169.translatedRoot Elkies28.K28Q067.datum170.translatedRoot
    Elkies28.K28Q067.datum168.exponent Elkies28.K28Q067.datum169.exponent Elkies28.K28Q067.datum170.exponent
    Elkies28.K28Q067.datum168.root Elkies28.K28Q067.datum169.root Elkies28.K28Q067.datum170.root
    44385 44386 44387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum168 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum168 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum168 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum169 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum169 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum169 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum170 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum170 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum170 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141074) =
      [(44385, 2), (44386, 2), (44387, 2)])

/-- Fully split scalar CSR row 141075, above 538763. -/
theorem row_141075 : ordinaryPi (FullData.A.row (141075 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 538763) := ⟨Elkies28.K28Q067.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141075 : Fin 149155) 538763
    Elkies28.K28Q067.datum174.translatedRoot Elkies28.K28Q067.datum175.translatedRoot Elkies28.K28Q067.datum176.translatedRoot
    Elkies28.K28Q067.datum174.exponent Elkies28.K28Q067.datum175.exponent Elkies28.K28Q067.datum176.exponent
    Elkies28.K28Q067.datum174.root Elkies28.K28Q067.datum175.root Elkies28.K28Q067.datum176.root
    44391 44392 44393
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum174 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum174 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum174 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum175 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum175 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum175 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum176 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum176 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum176 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44393, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141075) =
      [(44391, 2), (44392, 2), (44393, 2)])

/-- Fully split scalar CSR row 141076, above 538771. -/
theorem row_141076 : ordinaryPi (FullData.A.row (141076 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 538771) := ⟨Elkies28.K28Q067.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141076 : Fin 149155) 538771
    Elkies28.K28Q067.datum177.translatedRoot Elkies28.K28Q067.datum178.translatedRoot Elkies28.K28Q067.datum179.translatedRoot
    Elkies28.K28Q067.datum177.exponent Elkies28.K28Q067.datum178.exponent Elkies28.K28Q067.datum179.exponent
    Elkies28.K28Q067.datum177.root Elkies28.K28Q067.datum178.root Elkies28.K28Q067.datum179.root
    44394 44395 44396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum177 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum177 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum177 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum178 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum178 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum179 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum179 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141076) =
      [(44394, 2), (44395, 2), (44396, 2)])

/-- Fully split scalar CSR row 141077, above 538841. -/
theorem row_141077 : ordinaryPi (FullData.A.row (141077 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 538841) := ⟨Elkies28.K28Q067.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141077 : Fin 149155) 538841
    Elkies28.K28Q067.datum185.translatedRoot Elkies28.K28Q067.datum186.translatedRoot Elkies28.K28Q067.datum187.translatedRoot
    Elkies28.K28Q067.datum185.exponent Elkies28.K28Q067.datum186.exponent Elkies28.K28Q067.datum187.exponent
    Elkies28.K28Q067.datum185.root Elkies28.K28Q067.datum186.root Elkies28.K28Q067.datum187.root
    44402 44403 44404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum185 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum185 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum185 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum186 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum186 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum186 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum187 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum187 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum187 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141077) =
      [(44402, 2), (44403, 2), (44404, 2)])

/-- Fully split scalar CSR row 141078, above 538927. -/
theorem row_141078 : ordinaryPi (FullData.A.row (141078 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 538927) := ⟨Elkies28.K28Q067.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141078 : Fin 149155) 538927
    Elkies28.K28Q067.datum191.translatedRoot Elkies28.K28Q067.datum192.translatedRoot Elkies28.K28Q067.datum193.translatedRoot
    Elkies28.K28Q067.datum191.exponent Elkies28.K28Q067.datum192.exponent Elkies28.K28Q067.datum193.exponent
    Elkies28.K28Q067.datum191.root Elkies28.K28Q067.datum192.root Elkies28.K28Q067.datum193.root
    44408 44409 44410
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum191 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum191 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum191 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum192 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum192 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum192 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum193 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum193 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum193 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44410, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141078) =
      [(44408, 2), (44409, 2), (44410, 2)])

/-- Fully split scalar CSR row 141079, above 539047. -/
theorem row_141079 : ordinaryPi (FullData.A.row (141079 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539047) := ⟨Elkies28.K28Q067.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141079 : Fin 149155) 539047
    Elkies28.K28Q067.datum199.translatedRoot Elkies28.K28Q067.datum200.translatedRoot Elkies28.K28Q067.datum201.translatedRoot
    Elkies28.K28Q067.datum199.exponent Elkies28.K28Q067.datum200.exponent Elkies28.K28Q067.datum201.exponent
    Elkies28.K28Q067.datum199.root Elkies28.K28Q067.datum200.root Elkies28.K28Q067.datum201.root
    44416 44417 44418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum199 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum199 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum199 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum200 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum200 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum200 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum201 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum201 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum201 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141079) =
      [(44416, 2), (44417, 2), (44418, 2)])

/-- Fully split scalar CSR row 141080, above 539093. -/
theorem row_141080 : ordinaryPi (FullData.A.row (141080 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539093) := ⟨Elkies28.K28Q067.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141080 : Fin 149155) 539093
    Elkies28.K28Q067.datum203.translatedRoot Elkies28.K28Q067.datum204.translatedRoot Elkies28.K28Q067.datum205.translatedRoot
    Elkies28.K28Q067.datum203.exponent Elkies28.K28Q067.datum204.exponent Elkies28.K28Q067.datum205.exponent
    Elkies28.K28Q067.datum203.root Elkies28.K28Q067.datum204.root Elkies28.K28Q067.datum205.root
    44420 44421 44422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum203 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum203 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum204 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum204 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum205 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum205 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum205 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141080) =
      [(44420, 2), (44421, 2), (44422, 2)])

/-- Fully split scalar CSR row 141081, above 539113. -/
theorem row_141081 : ordinaryPi (FullData.A.row (141081 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539113) := ⟨Elkies28.K28Q067.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141081 : Fin 149155) 539113
    Elkies28.K28Q067.datum209.translatedRoot Elkies28.K28Q067.datum210.translatedRoot Elkies28.K28Q067.datum211.translatedRoot
    Elkies28.K28Q067.datum209.exponent Elkies28.K28Q067.datum210.exponent Elkies28.K28Q067.datum211.exponent
    Elkies28.K28Q067.datum209.root Elkies28.K28Q067.datum210.root Elkies28.K28Q067.datum211.root
    44426 44427 44428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum209 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum209 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum210 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum210 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum210 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum211 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum211 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum211 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141081) =
      [(44426, 2), (44427, 2), (44428, 2)])

/-- Fully split scalar CSR row 141082, above 539141. -/
theorem row_141082 : ordinaryPi (FullData.A.row (141082 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539141) := ⟨Elkies28.K28Q067.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141082 : Fin 149155) 539141
    Elkies28.K28Q067.datum212.translatedRoot Elkies28.K28Q067.datum213.translatedRoot Elkies28.K28Q067.datum214.translatedRoot
    Elkies28.K28Q067.datum212.exponent Elkies28.K28Q067.datum213.exponent Elkies28.K28Q067.datum214.exponent
    Elkies28.K28Q067.datum212.root Elkies28.K28Q067.datum213.root Elkies28.K28Q067.datum214.root
    44429 44430 44431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum212 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum212 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum212 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum213 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum213 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum213 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum214 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum214 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum214 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141082) =
      [(44429, 2), (44430, 2), (44431, 2)])

/-- Fully split scalar CSR row 141083, above 539159. -/
theorem row_141083 : ordinaryPi (FullData.A.row (141083 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539159) := ⟨Elkies28.K28Q067.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141083 : Fin 149155) 539159
    Elkies28.K28Q067.datum216.translatedRoot Elkies28.K28Q067.datum217.translatedRoot Elkies28.K28Q067.datum218.translatedRoot
    Elkies28.K28Q067.datum216.exponent Elkies28.K28Q067.datum217.exponent Elkies28.K28Q067.datum218.exponent
    Elkies28.K28Q067.datum216.root Elkies28.K28Q067.datum217.root Elkies28.K28Q067.datum218.root
    44433 44434 44435
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum216 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum216 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum216 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum217 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum217 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum218 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum218 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum218 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44435, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141083) =
      [(44433, 2), (44434, 2), (44435, 2)])

/-- Fully split scalar CSR row 141084, above 539237. -/
theorem row_141084 : ordinaryPi (FullData.A.row (141084 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539237) := ⟨Elkies28.K28Q067.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141084 : Fin 149155) 539237
    Elkies28.K28Q067.datum224.translatedRoot Elkies28.K28Q067.datum225.translatedRoot Elkies28.K28Q067.datum226.translatedRoot
    Elkies28.K28Q067.datum224.exponent Elkies28.K28Q067.datum225.exponent Elkies28.K28Q067.datum226.exponent
    Elkies28.K28Q067.datum224.root Elkies28.K28Q067.datum225.root Elkies28.K28Q067.datum226.root
    44441 44442 44443
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum224 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum224 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum225 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum225 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum226 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum226 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44443, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141084) =
      [(44441, 2), (44442, 2), (44443, 2)])

/-- Fully split scalar CSR row 141085, above 539321. -/
theorem row_141085 : ordinaryPi (FullData.A.row (141085 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539321) := ⟨Elkies28.K28Q067.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141085 : Fin 149155) 539321
    Elkies28.K28Q067.datum232.translatedRoot Elkies28.K28Q067.datum233.translatedRoot Elkies28.K28Q067.datum234.translatedRoot
    Elkies28.K28Q067.datum232.exponent Elkies28.K28Q067.datum233.exponent Elkies28.K28Q067.datum234.exponent
    Elkies28.K28Q067.datum232.root Elkies28.K28Q067.datum233.root Elkies28.K28Q067.datum234.root
    44449 44450 44451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum232 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum232 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum232 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum233 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum233 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum233 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum234 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum234 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum234 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141085) =
      [(44449, 2), (44450, 2), (44451, 2)])

/-- Fully split scalar CSR row 141086, above 539347. -/
theorem row_141086 : ordinaryPi (FullData.A.row (141086 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539347) := ⟨Elkies28.K28Q067.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141086 : Fin 149155) 539347
    Elkies28.K28Q067.datum236.translatedRoot Elkies28.K28Q067.datum237.translatedRoot Elkies28.K28Q067.datum238.translatedRoot
    Elkies28.K28Q067.datum236.exponent Elkies28.K28Q067.datum237.exponent Elkies28.K28Q067.datum238.exponent
    Elkies28.K28Q067.datum236.root Elkies28.K28Q067.datum237.root Elkies28.K28Q067.datum238.root
    44453 44454 44455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum236 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum236 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum237 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum237 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum238 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum238 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum238 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141086) =
      [(44453, 2), (44454, 2), (44455, 2)])

/-- Fully split scalar CSR row 141087, above 539479. -/
theorem row_141087 : ordinaryPi (FullData.A.row (141087 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539479) := ⟨Elkies28.K28Q067.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141087 : Fin 149155) 539479
    Elkies28.K28Q067.datum244.translatedRoot Elkies28.K28Q067.datum245.translatedRoot Elkies28.K28Q067.datum246.translatedRoot
    Elkies28.K28Q067.datum244.exponent Elkies28.K28Q067.datum245.exponent Elkies28.K28Q067.datum246.exponent
    Elkies28.K28Q067.datum244.root Elkies28.K28Q067.datum245.root Elkies28.K28Q067.datum246.root
    44461 44462 44463
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum244 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum244 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum244 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum245 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum245 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum245 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum246 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum246 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum246 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44463, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141087) =
      [(44461, 2), (44462, 2), (44463, 2)])

/-- Fully split scalar CSR row 141088, above 539501. -/
theorem row_141088 : ordinaryPi (FullData.A.row (141088 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539501) := ⟨Elkies28.K28Q067.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141088 : Fin 149155) 539501
    Elkies28.K28Q067.datum247.translatedRoot Elkies28.K28Q067.datum248.translatedRoot Elkies28.K28Q067.datum249.translatedRoot
    Elkies28.K28Q067.datum247.exponent Elkies28.K28Q067.datum248.exponent Elkies28.K28Q067.datum249.exponent
    Elkies28.K28Q067.datum247.root Elkies28.K28Q067.datum248.root Elkies28.K28Q067.datum249.root
    44464 44465 44466
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum247 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum247 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum248 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum248 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum248 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum249 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum249 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44466, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141088) =
      [(44464, 2), (44465, 2), (44466, 2)])

/-- Fully split scalar CSR row 141089, above 539507. -/
theorem row_141089 : ordinaryPi (FullData.A.row (141089 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539507) := ⟨Elkies28.K28Q067.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141089 : Fin 149155) 539507
    Elkies28.K28Q067.datum250.translatedRoot Elkies28.K28Q067.datum251.translatedRoot Elkies28.K28Q067.datum252.translatedRoot
    Elkies28.K28Q067.datum250.exponent Elkies28.K28Q067.datum251.exponent Elkies28.K28Q067.datum252.exponent
    Elkies28.K28Q067.datum250.root Elkies28.K28Q067.datum251.root Elkies28.K28Q067.datum252.root
    44467 44468 44469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum250 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum250 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum250 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum251 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum251 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum251 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum252 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum252 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum252 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141089) =
      [(44467, 2), (44468, 2), (44469, 2)])

/-- Fully split scalar CSR row 141090, above 539509. -/
theorem row_141090 : ordinaryPi (FullData.A.row (141090 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539509) := ⟨Elkies28.K28Q067.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141090 : Fin 149155) 539509
    Elkies28.K28Q067.datum253.translatedRoot Elkies28.K28Q067.datum254.translatedRoot Elkies28.K28Q067.datum255.translatedRoot
    Elkies28.K28Q067.datum253.exponent Elkies28.K28Q067.datum254.exponent Elkies28.K28Q067.datum255.exponent
    Elkies28.K28Q067.datum253.root Elkies28.K28Q067.datum254.root Elkies28.K28Q067.datum255.root
    44470 44471 44472
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum253 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum253 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum253 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum254 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum254 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum255 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum255 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44472, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141090) =
      [(44470, 2), (44471, 2), (44472, 2)])

/-- Fully split scalar CSR row 141091, above 539573. -/
theorem row_141091 : ordinaryPi (FullData.A.row (141091 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539573) := ⟨Elkies28.K28Q067.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141091 : Fin 149155) 539573
    Elkies28.K28Q067.datum256.translatedRoot Elkies28.K28Q067.datum257.translatedRoot Elkies28.K28Q067.datum258.translatedRoot
    Elkies28.K28Q067.datum256.exponent Elkies28.K28Q067.datum257.exponent Elkies28.K28Q067.datum258.exponent
    Elkies28.K28Q067.datum256.root Elkies28.K28Q067.datum257.root Elkies28.K28Q067.datum258.root
    44473 44474 44475
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum256 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum256 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum257 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum257 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum257 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum258 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum258 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum258 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44475, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141091) =
      [(44473, 2), (44474, 2), (44475, 2)])

/-- Fully split scalar CSR row 141092, above 539687. -/
theorem row_141092 : ordinaryPi (FullData.A.row (141092 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539687) := ⟨Elkies28.K28Q067.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141092 : Fin 149155) 539687
    Elkies28.K28Q067.datum264.translatedRoot Elkies28.K28Q067.datum265.translatedRoot Elkies28.K28Q067.datum266.translatedRoot
    Elkies28.K28Q067.datum264.exponent Elkies28.K28Q067.datum265.exponent Elkies28.K28Q067.datum266.exponent
    Elkies28.K28Q067.datum264.root Elkies28.K28Q067.datum265.root Elkies28.K28Q067.datum266.root
    44481 44482 44483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum264 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum264 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum264 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum265 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum265 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum265 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum266 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum266 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum266 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141092) =
      [(44481, 2), (44482, 2), (44483, 2)])

/-- Fully split scalar CSR row 141093, above 539713. -/
theorem row_141093 : ordinaryPi (FullData.A.row (141093 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539713) := ⟨Elkies28.K28Q067.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141093 : Fin 149155) 539713
    Elkies28.K28Q067.datum268.translatedRoot Elkies28.K28Q067.datum269.translatedRoot Elkies28.K28Q067.datum270.translatedRoot
    Elkies28.K28Q067.datum268.exponent Elkies28.K28Q067.datum269.exponent Elkies28.K28Q067.datum270.exponent
    Elkies28.K28Q067.datum268.root Elkies28.K28Q067.datum269.root Elkies28.K28Q067.datum270.root
    44485 44486 44487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum268 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum268 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum268 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum269 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum269 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum269 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum270 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum270 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum270 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141093) =
      [(44485, 2), (44486, 2), (44487, 2)])

/-- Fully split scalar CSR row 141094, above 539761. -/
theorem row_141094 : ordinaryPi (FullData.A.row (141094 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539761) := ⟨Elkies28.K28Q067.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141094 : Fin 149155) 539761
    Elkies28.K28Q067.datum273.translatedRoot Elkies28.K28Q067.datum274.translatedRoot Elkies28.K28Q067.datum275.translatedRoot
    Elkies28.K28Q067.datum273.exponent Elkies28.K28Q067.datum274.exponent Elkies28.K28Q067.datum275.exponent
    Elkies28.K28Q067.datum273.root Elkies28.K28Q067.datum274.root Elkies28.K28Q067.datum275.root
    44490 44491 44492
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum273 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum273 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum273 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum274 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum274 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum275 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum275 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44492, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141094) =
      [(44490, 2), (44491, 2), (44492, 2)])

/-- Fully split scalar CSR row 141095, above 539899. -/
theorem row_141095 : ordinaryPi (FullData.A.row (141095 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539899) := ⟨Elkies28.K28Q067.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141095 : Fin 149155) 539899
    Elkies28.K28Q067.datum282.translatedRoot Elkies28.K28Q067.datum283.translatedRoot Elkies28.K28Q067.datum284.translatedRoot
    Elkies28.K28Q067.datum282.exponent Elkies28.K28Q067.datum283.exponent Elkies28.K28Q067.datum284.exponent
    Elkies28.K28Q067.datum282.root Elkies28.K28Q067.datum283.root Elkies28.K28Q067.datum284.root
    44499 44500 44501
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum282 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum282 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum282 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum283 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum283 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum283 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum284 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum284 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum284 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44501, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141095) =
      [(44499, 2), (44500, 2), (44501, 2)])

/-- Fully split scalar CSR row 141096, above 539993. -/
theorem row_141096 : ordinaryPi (FullData.A.row (141096 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 539993) := ⟨Elkies28.K28Q067.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141096 : Fin 149155) 539993
    Elkies28.K28Q067.datum287.translatedRoot Elkies28.K28Q067.datum288.translatedRoot Elkies28.K28Q067.datum289.translatedRoot
    Elkies28.K28Q067.datum287.exponent Elkies28.K28Q067.datum288.exponent Elkies28.K28Q067.datum289.exponent
    Elkies28.K28Q067.datum287.root Elkies28.K28Q067.datum288.root Elkies28.K28Q067.datum289.root
    44504 44505 44506
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum287 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum287 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum288 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum288 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum289 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum289 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum289 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44506, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141096) =
      [(44504, 2), (44505, 2), (44506, 2)])

/-- Fully split scalar CSR row 141097, above 540041. -/
theorem row_141097 : ordinaryPi (FullData.A.row (141097 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 540041) := ⟨Elkies28.K28Q067.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141097 : Fin 149155) 540041
    Elkies28.K28Q067.datum290.translatedRoot Elkies28.K28Q067.datum291.translatedRoot Elkies28.K28Q067.datum292.translatedRoot
    Elkies28.K28Q067.datum290.exponent Elkies28.K28Q067.datum291.exponent Elkies28.K28Q067.datum292.exponent
    Elkies28.K28Q067.datum290.root Elkies28.K28Q067.datum291.root Elkies28.K28Q067.datum292.root
    44507 44508 44509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum290 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum290 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum290 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum291 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum291 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum292 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum292 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141097) =
      [(44507, 2), (44508, 2), (44509, 2)])

/-- Fully split scalar CSR row 141098, above 540061. -/
theorem row_141098 : ordinaryPi (FullData.A.row (141098 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 540061) := ⟨Elkies28.K28Q067.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141098 : Fin 149155) 540061
    Elkies28.K28Q067.datum293.translatedRoot Elkies28.K28Q067.datum294.translatedRoot Elkies28.K28Q067.datum295.translatedRoot
    Elkies28.K28Q067.datum293.exponent Elkies28.K28Q067.datum294.exponent Elkies28.K28Q067.datum295.exponent
    Elkies28.K28Q067.datum293.root Elkies28.K28Q067.datum294.root Elkies28.K28Q067.datum295.root
    44510 44511 44512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum293 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum293 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum294 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum294 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum294 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum295 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum295 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum295 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141098) =
      [(44510, 2), (44511, 2), (44512, 2)])

/-- Fully split scalar CSR row 141099, above 540139. -/
theorem row_141099 : ordinaryPi (FullData.A.row (141099 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 540139) := ⟨Elkies28.K28Q067.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141099 : Fin 149155) 540139
    Elkies28.K28Q067.datum298.translatedRoot Elkies28.K28Q067.datum299.translatedRoot Elkies28.K28Q067.datum300.translatedRoot
    Elkies28.K28Q067.datum298.exponent Elkies28.K28Q067.datum299.exponent Elkies28.K28Q067.datum300.exponent
    Elkies28.K28Q067.datum298.root Elkies28.K28Q067.datum299.root Elkies28.K28Q067.datum300.root
    44515 44516 44517
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum298 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum298 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum298 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum299 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum299 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum299 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum300 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum300 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum300 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44517, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141099) =
      [(44515, 2), (44516, 2), (44517, 2)])

/-- Fully split scalar CSR row 141100, above 540269. -/
theorem row_141100 : ordinaryPi (FullData.A.row (141100 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 540269) := ⟨Elkies28.K28Q067.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141100 : Fin 149155) 540269
    Elkies28.K28Q067.datum309.translatedRoot Elkies28.K28Q067.datum310.translatedRoot Elkies28.K28Q067.datum311.translatedRoot
    Elkies28.K28Q067.datum309.exponent Elkies28.K28Q067.datum310.exponent Elkies28.K28Q067.datum311.exponent
    Elkies28.K28Q067.datum309.root Elkies28.K28Q067.datum310.root Elkies28.K28Q067.datum311.root
    44526 44527 44528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum309 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum309 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum310 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum310 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum310 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum311 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum311 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum311 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141100) =
      [(44526, 2), (44527, 2), (44528, 2)])

/-- Fully split scalar CSR row 141101, above 540383. -/
theorem row_141101 : ordinaryPi (FullData.A.row (141101 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 540383) := ⟨Elkies28.K28Q067.datum316.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141101 : Fin 149155) 540383
    Elkies28.K28Q067.datum316.translatedRoot Elkies28.K28Q067.datum317.translatedRoot Elkies28.K28Q067.datum318.translatedRoot
    Elkies28.K28Q067.datum316.exponent Elkies28.K28Q067.datum317.exponent Elkies28.K28Q067.datum318.exponent
    Elkies28.K28Q067.datum316.root Elkies28.K28Q067.datum317.root Elkies28.K28Q067.datum318.root
    44533 44534 44535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum316 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum316 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum316 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum317 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum317 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum317 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum318 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum318 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141101) =
      [(44533, 2), (44534, 2), (44535, 2)])

/-- Fully split scalar CSR row 141102, above 540461. -/
theorem row_141102 : ordinaryPi (FullData.A.row (141102 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 540461) := ⟨Elkies28.K28Q067.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141102 : Fin 149155) 540461
    Elkies28.K28Q067.datum322.translatedRoot Elkies28.K28Q067.datum323.translatedRoot Elkies28.K28Q067.datum324.translatedRoot
    Elkies28.K28Q067.datum322.exponent Elkies28.K28Q067.datum323.exponent Elkies28.K28Q067.datum324.exponent
    Elkies28.K28Q067.datum322.root Elkies28.K28Q067.datum323.root Elkies28.K28Q067.datum324.root
    44539 44540 44541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum322 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum322 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum322 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum323 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum323 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum323 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum324 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum324 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum324 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141102) =
      [(44539, 2), (44540, 2), (44541, 2)])

/-- Fully split scalar CSR row 141103, above 540541. -/
theorem row_141103 : ordinaryPi (FullData.A.row (141103 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 540541) := ⟨Elkies28.K28Q067.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141103 : Fin 149155) 540541
    Elkies28.K28Q067.datum327.translatedRoot Elkies28.K28Q067.datum328.translatedRoot Elkies28.K28Q067.datum329.translatedRoot
    Elkies28.K28Q067.datum327.exponent Elkies28.K28Q067.datum328.exponent Elkies28.K28Q067.datum329.exponent
    Elkies28.K28Q067.datum327.root Elkies28.K28Q067.datum328.root Elkies28.K28Q067.datum329.root
    44544 44545 44546
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum327 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum327 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum327 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum328 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum328 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum328 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum329 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum329 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum329 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44546, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141103) =
      [(44544, 2), (44545, 2), (44546, 2)])

/-- Fully split scalar CSR row 141104, above 540557. -/
theorem row_141104 : ordinaryPi (FullData.A.row (141104 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 540557) := ⟨Elkies28.K28Q067.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141104 : Fin 149155) 540557
    Elkies28.K28Q067.datum330.translatedRoot Elkies28.K28Q067.datum331.translatedRoot Elkies28.K28Q067.datum332.translatedRoot
    Elkies28.K28Q067.datum330.exponent Elkies28.K28Q067.datum331.exponent Elkies28.K28Q067.datum332.exponent
    Elkies28.K28Q067.datum330.root Elkies28.K28Q067.datum331.root Elkies28.K28Q067.datum332.root
    44547 44548 44549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum330 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum330 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum331 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum331 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum332 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum332 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141104) =
      [(44547, 2), (44548, 2), (44549, 2)])

/-- Fully split scalar CSR row 141105, above 540559. -/
theorem row_141105 : ordinaryPi (FullData.A.row (141105 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 540559) := ⟨Elkies28.K28Q067.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141105 : Fin 149155) 540559
    Elkies28.K28Q067.datum333.translatedRoot Elkies28.K28Q067.datum334.translatedRoot Elkies28.K28Q067.datum335.translatedRoot
    Elkies28.K28Q067.datum333.exponent Elkies28.K28Q067.datum334.exponent Elkies28.K28Q067.datum335.exponent
    Elkies28.K28Q067.datum333.root Elkies28.K28Q067.datum334.root Elkies28.K28Q067.datum335.root
    44550 44551 44552
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum333 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum333 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum333 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum334 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum334 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum334 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum335 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum335 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum335 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44552, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141105) =
      [(44550, 2), (44551, 2), (44552, 2)])

/-- Fully split scalar CSR row 141106, above 540629. -/
theorem row_141106 : ordinaryPi (FullData.A.row (141106 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 540629) := ⟨Elkies28.K28Q067.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141106 : Fin 149155) 540629
    Elkies28.K28Q067.datum340.translatedRoot Elkies28.K28Q067.datum341.translatedRoot Elkies28.K28Q067.datum342.translatedRoot
    Elkies28.K28Q067.datum340.exponent Elkies28.K28Q067.datum341.exponent Elkies28.K28Q067.datum342.exponent
    Elkies28.K28Q067.datum340.root Elkies28.K28Q067.datum341.root Elkies28.K28Q067.datum342.root
    44557 44558 44559
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum340 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum340 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum341 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum341 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum342 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum342 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum342 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44559, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141106) =
      [(44557, 2), (44558, 2), (44559, 2)])

/-- Fully split scalar CSR row 141107, above 540703. -/
theorem row_141107 : ordinaryPi (FullData.A.row (141107 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 540703) := ⟨Elkies28.K28Q067.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141107 : Fin 149155) 540703
    Elkies28.K28Q067.datum348.translatedRoot Elkies28.K28Q067.datum349.translatedRoot Elkies28.K28Q067.datum350.translatedRoot
    Elkies28.K28Q067.datum348.exponent Elkies28.K28Q067.datum349.exponent Elkies28.K28Q067.datum350.exponent
    Elkies28.K28Q067.datum348.root Elkies28.K28Q067.datum349.root Elkies28.K28Q067.datum350.root
    44565 44566 44567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum348 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum348 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum348 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum349 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum349 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum350 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum350 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum350 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141107) =
      [(44565, 2), (44566, 2), (44567, 2)])

/-- Fully split scalar CSR row 141108, above 540751. -/
theorem row_141108 : ordinaryPi (FullData.A.row (141108 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 540751) := ⟨Elkies28.K28Q067.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141108 : Fin 149155) 540751
    Elkies28.K28Q067.datum352.translatedRoot Elkies28.K28Q067.datum353.translatedRoot Elkies28.K28Q067.datum354.translatedRoot
    Elkies28.K28Q067.datum352.exponent Elkies28.K28Q067.datum353.exponent Elkies28.K28Q067.datum354.exponent
    Elkies28.K28Q067.datum352.root Elkies28.K28Q067.datum353.root Elkies28.K28Q067.datum354.root
    44569 44570 44571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum352 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum352 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum352 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum353 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum353 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum354 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum354 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141108) =
      [(44569, 2), (44570, 2), (44571, 2)])

/-- Fully split scalar CSR row 141109, above 540773. -/
theorem row_141109 : ordinaryPi (FullData.A.row (141109 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 540773) := ⟨Elkies28.K28Q067.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141109 : Fin 149155) 540773
    Elkies28.K28Q067.datum355.translatedRoot Elkies28.K28Q067.datum356.translatedRoot Elkies28.K28Q067.datum357.translatedRoot
    Elkies28.K28Q067.datum355.exponent Elkies28.K28Q067.datum356.exponent Elkies28.K28Q067.datum357.exponent
    Elkies28.K28Q067.datum355.root Elkies28.K28Q067.datum356.root Elkies28.K28Q067.datum357.root
    44572 44573 44574
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum355 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum355 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum355 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum356 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum356 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum356 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum357 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum357 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum357 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44574, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141109) =
      [(44572, 2), (44573, 2), (44574, 2)])

/-- Fully split scalar CSR row 141110, above 541061. -/
theorem row_141110 : ordinaryPi (FullData.A.row (141110 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 541061) := ⟨Elkies28.K28Q067.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141110 : Fin 149155) 541061
    Elkies28.K28Q067.datum368.translatedRoot Elkies28.K28Q067.datum369.translatedRoot Elkies28.K28Q067.datum370.translatedRoot
    Elkies28.K28Q067.datum368.exponent Elkies28.K28Q067.datum369.exponent Elkies28.K28Q067.datum370.exponent
    Elkies28.K28Q067.datum368.root Elkies28.K28Q067.datum369.root Elkies28.K28Q067.datum370.root
    44585 44586 44587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum368 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum368 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum368 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum369 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum369 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum370 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum370 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141110) =
      [(44585, 2), (44586, 2), (44587, 2)])

/-- Fully split scalar CSR row 141111, above 541129. -/
theorem row_141111 : ordinaryPi (FullData.A.row (141111 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 541129) := ⟨Elkies28.K28Q067.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141111 : Fin 149155) 541129
    Elkies28.K28Q067.datum372.translatedRoot Elkies28.K28Q067.datum373.translatedRoot Elkies28.K28Q067.datum374.translatedRoot
    Elkies28.K28Q067.datum372.exponent Elkies28.K28Q067.datum373.exponent Elkies28.K28Q067.datum374.exponent
    Elkies28.K28Q067.datum372.root Elkies28.K28Q067.datum373.root Elkies28.K28Q067.datum374.root
    44589 44590 44591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum372 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum372 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum372 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum373 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum373 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum373 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum374 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum374 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum374 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141111) =
      [(44589, 2), (44590, 2), (44591, 2)])

/-- Fully split scalar CSR row 141112, above 541133. -/
theorem row_141112 : ordinaryPi (FullData.A.row (141112 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 541133) := ⟨Elkies28.K28Q067.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141112 : Fin 149155) 541133
    Elkies28.K28Q067.datum375.translatedRoot Elkies28.K28Q067.datum376.translatedRoot Elkies28.K28Q067.datum377.translatedRoot
    Elkies28.K28Q067.datum375.exponent Elkies28.K28Q067.datum376.exponent Elkies28.K28Q067.datum377.exponent
    Elkies28.K28Q067.datum375.root Elkies28.K28Q067.datum376.root Elkies28.K28Q067.datum377.root
    44592 44593 44594
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum375 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum375 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum375 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum376 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum376 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum376 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum377 ∈ Elkies28.K28C222.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum377 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum377 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44594, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141112) =
      [(44592, 2), (44593, 2), (44594, 2)])

/-- Fully split scalar CSR row 141113, above 541361. -/
theorem row_141113 : ordinaryPi (FullData.A.row (141113 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 541361) := ⟨Elkies28.K28Q067.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141113 : Fin 149155) 541361
    Elkies28.K28Q067.datum384.translatedRoot Elkies28.K28Q067.datum385.translatedRoot Elkies28.K28Q067.datum386.translatedRoot
    Elkies28.K28Q067.datum384.exponent Elkies28.K28Q067.datum385.exponent Elkies28.K28Q067.datum386.exponent
    Elkies28.K28Q067.datum384.root Elkies28.K28Q067.datum385.root Elkies28.K28Q067.datum386.root
    44601 44602 44603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum384 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum384 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum385 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum385 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum385 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum386 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum386 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum386 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141113) =
      [(44601, 2), (44602, 2), (44603, 2)])

/-- Fully split scalar CSR row 141114, above 541363. -/
theorem row_141114 : ordinaryPi (FullData.A.row (141114 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 541363) := ⟨Elkies28.K28Q067.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141114 : Fin 149155) 541363
    Elkies28.K28Q067.datum387.translatedRoot Elkies28.K28Q067.datum388.translatedRoot Elkies28.K28Q067.datum389.translatedRoot
    Elkies28.K28Q067.datum387.exponent Elkies28.K28Q067.datum388.exponent Elkies28.K28Q067.datum389.exponent
    Elkies28.K28Q067.datum387.root Elkies28.K28Q067.datum388.root Elkies28.K28Q067.datum389.root
    44604 44605 44606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum387 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum387 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum387 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum388 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum388 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum388 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum389 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum389 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum389 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141114) =
      [(44604, 2), (44605, 2), (44606, 2)])

/-- Fully split scalar CSR row 141115, above 541381. -/
theorem row_141115 : ordinaryPi (FullData.A.row (141115 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 541381) := ⟨Elkies28.K28Q067.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141115 : Fin 149155) 541381
    Elkies28.K28Q067.datum391.translatedRoot Elkies28.K28Q067.datum392.translatedRoot Elkies28.K28Q067.datum393.translatedRoot
    Elkies28.K28Q067.datum391.exponent Elkies28.K28Q067.datum392.exponent Elkies28.K28Q067.datum393.exponent
    Elkies28.K28Q067.datum391.root Elkies28.K28Q067.datum392.root Elkies28.K28Q067.datum393.root
    44608 44609 44610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum391 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum391 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum391 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum392 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum392 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum392 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum393 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum393 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum393 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141115) =
      [(44608, 2), (44609, 2), (44610, 2)])

/-- Fully split scalar CSR row 141116, above 541507. -/
theorem row_141116 : ordinaryPi (FullData.A.row (141116 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 541507) := ⟨Elkies28.K28Q067.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141116 : Fin 149155) 541507
    Elkies28.K28Q067.datum398.translatedRoot Elkies28.K28Q067.datum399.translatedRoot Elkies28.K28Q068.datum000.translatedRoot
    Elkies28.K28Q067.datum398.exponent Elkies28.K28Q067.datum399.exponent Elkies28.K28Q068.datum000.exponent
    Elkies28.K28Q067.datum398.root Elkies28.K28Q067.datum399.root Elkies28.K28Q068.datum000.root
    44615 44616 44617
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum398 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum398 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum398 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum399 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum399 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum399 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum000 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum000 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum000 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44617, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141116) =
      [(44615, 2), (44616, 2), (44617, 2)])

/-- Fully split scalar CSR row 141117, above 541631. -/
theorem row_141117 : ordinaryPi (FullData.A.row (141117 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 541631) := ⟨Elkies28.K28Q068.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141117 : Fin 149155) 541631
    Elkies28.K28Q068.datum008.translatedRoot Elkies28.K28Q068.datum009.translatedRoot Elkies28.K28Q068.datum010.translatedRoot
    Elkies28.K28Q068.datum008.exponent Elkies28.K28Q068.datum009.exponent Elkies28.K28Q068.datum010.exponent
    Elkies28.K28Q068.datum008.root Elkies28.K28Q068.datum009.root Elkies28.K28Q068.datum010.root
    44625 44626 44627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum008 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum008 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum008 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum009 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum009 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum009 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum010 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum010 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum010 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141117) =
      [(44625, 2), (44626, 2), (44627, 2)])

/-- Fully split scalar CSR row 141118, above 541657. -/
theorem row_141118 : ordinaryPi (FullData.A.row (141118 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 541657) := ⟨Elkies28.K28Q068.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141118 : Fin 149155) 541657
    Elkies28.K28Q068.datum011.translatedRoot Elkies28.K28Q068.datum012.translatedRoot Elkies28.K28Q068.datum013.translatedRoot
    Elkies28.K28Q068.datum011.exponent Elkies28.K28Q068.datum012.exponent Elkies28.K28Q068.datum013.exponent
    Elkies28.K28Q068.datum011.root Elkies28.K28Q068.datum012.root Elkies28.K28Q068.datum013.root
    44628 44629 44630
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum011 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum011 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum011 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum012 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum012 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum012 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum013 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum013 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum013 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44630, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141118) =
      [(44628, 2), (44629, 2), (44630, 2)])

/-- Fully split scalar CSR row 141119, above 541763. -/
theorem row_141119 : ordinaryPi (FullData.A.row (141119 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 541763) := ⟨Elkies28.K28Q068.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141119 : Fin 149155) 541763
    Elkies28.K28Q068.datum020.translatedRoot Elkies28.K28Q068.datum021.translatedRoot Elkies28.K28Q068.datum022.translatedRoot
    Elkies28.K28Q068.datum020.exponent Elkies28.K28Q068.datum021.exponent Elkies28.K28Q068.datum022.exponent
    Elkies28.K28Q068.datum020.root Elkies28.K28Q068.datum021.root Elkies28.K28Q068.datum022.root
    44637 44638 44639
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum020 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum020 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum020 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum021 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum021 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum021 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum022 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum022 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum022 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44639, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141119) =
      [(44637, 2), (44638, 2), (44639, 2)])

/-- Fully split scalar CSR row 141120, above 541951. -/
theorem row_141120 : ordinaryPi (FullData.A.row (141120 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 541951) := ⟨Elkies28.K28Q068.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141120 : Fin 149155) 541951
    Elkies28.K28Q068.datum029.translatedRoot Elkies28.K28Q068.datum030.translatedRoot Elkies28.K28Q068.datum031.translatedRoot
    Elkies28.K28Q068.datum029.exponent Elkies28.K28Q068.datum030.exponent Elkies28.K28Q068.datum031.exponent
    Elkies28.K28Q068.datum029.root Elkies28.K28Q068.datum030.root Elkies28.K28Q068.datum031.root
    44646 44647 44648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum029 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum029 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum029 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum030 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum030 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum030 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum031 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum031 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum031 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141120) =
      [(44646, 2), (44647, 2), (44648, 2)])

/-- Fully split scalar CSR row 141121, above 541967. -/
theorem row_141121 : ordinaryPi (FullData.A.row (141121 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 541967) := ⟨Elkies28.K28Q068.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141121 : Fin 149155) 541967
    Elkies28.K28Q068.datum032.translatedRoot Elkies28.K28Q068.datum033.translatedRoot Elkies28.K28Q068.datum034.translatedRoot
    Elkies28.K28Q068.datum032.exponent Elkies28.K28Q068.datum033.exponent Elkies28.K28Q068.datum034.exponent
    Elkies28.K28Q068.datum032.root Elkies28.K28Q068.datum033.root Elkies28.K28Q068.datum034.root
    44649 44650 44651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum032 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum032 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum032 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum033 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum033 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum033 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum034 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum034 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum034 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141121) =
      [(44649, 2), (44650, 2), (44651, 2)])

/-- Fully split scalar CSR row 141122, above 542131. -/
theorem row_141122 : ordinaryPi (FullData.A.row (141122 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 542131) := ⟨Elkies28.K28Q068.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141122 : Fin 149155) 542131
    Elkies28.K28Q068.datum044.translatedRoot Elkies28.K28Q068.datum045.translatedRoot Elkies28.K28Q068.datum046.translatedRoot
    Elkies28.K28Q068.datum044.exponent Elkies28.K28Q068.datum045.exponent Elkies28.K28Q068.datum046.exponent
    Elkies28.K28Q068.datum044.root Elkies28.K28Q068.datum045.root Elkies28.K28Q068.datum046.root
    44661 44662 44663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum044 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum044 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum044 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum045 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum045 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum045 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum046 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum046 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum046 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141122) =
      [(44661, 2), (44662, 2), (44663, 2)])

/-- Fully split scalar CSR row 141123, above 542183. -/
theorem row_141123 : ordinaryPi (FullData.A.row (141123 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 542183) := ⟨Elkies28.K28Q068.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141123 : Fin 149155) 542183
    Elkies28.K28Q068.datum050.translatedRoot Elkies28.K28Q068.datum051.translatedRoot Elkies28.K28Q068.datum052.translatedRoot
    Elkies28.K28Q068.datum050.exponent Elkies28.K28Q068.datum051.exponent Elkies28.K28Q068.datum052.exponent
    Elkies28.K28Q068.datum050.root Elkies28.K28Q068.datum051.root Elkies28.K28Q068.datum052.root
    44667 44668 44669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum050 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum050 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum050 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum051 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum051 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum051 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum052 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum052 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum052 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141123) =
      [(44667, 2), (44668, 2), (44669, 2)])

/-- Fully split scalar CSR row 141124, above 542189. -/
theorem row_141124 : ordinaryPi (FullData.A.row (141124 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 542189) := ⟨Elkies28.K28Q068.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141124 : Fin 149155) 542189
    Elkies28.K28Q068.datum053.translatedRoot Elkies28.K28Q068.datum054.translatedRoot Elkies28.K28Q068.datum055.translatedRoot
    Elkies28.K28Q068.datum053.exponent Elkies28.K28Q068.datum054.exponent Elkies28.K28Q068.datum055.exponent
    Elkies28.K28Q068.datum053.root Elkies28.K28Q068.datum054.root Elkies28.K28Q068.datum055.root
    44670 44671 44672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum053 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum053 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum053 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum054 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum054 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum054 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum055 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum055 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum055 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141124) =
      [(44670, 2), (44671, 2), (44672, 2)])

/-- Fully split scalar CSR row 141125, above 542299. -/
theorem row_141125 : ordinaryPi (FullData.A.row (141125 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 542299) := ⟨Elkies28.K28Q068.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141125 : Fin 149155) 542299
    Elkies28.K28Q068.datum063.translatedRoot Elkies28.K28Q068.datum064.translatedRoot Elkies28.K28Q068.datum065.translatedRoot
    Elkies28.K28Q068.datum063.exponent Elkies28.K28Q068.datum064.exponent Elkies28.K28Q068.datum065.exponent
    Elkies28.K28Q068.datum063.root Elkies28.K28Q068.datum064.root Elkies28.K28Q068.datum065.root
    44680 44681 44682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum063 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum063 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum063 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum064 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum064 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum064 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum065 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum065 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum065 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141125) =
      [(44680, 2), (44681, 2), (44682, 2)])

/-- Fully split scalar CSR row 141126, above 542489. -/
theorem row_141126 : ordinaryPi (FullData.A.row (141126 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 542489) := ⟨Elkies28.K28Q068.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141126 : Fin 149155) 542489
    Elkies28.K28Q068.datum072.translatedRoot Elkies28.K28Q068.datum073.translatedRoot Elkies28.K28Q068.datum074.translatedRoot
    Elkies28.K28Q068.datum072.exponent Elkies28.K28Q068.datum073.exponent Elkies28.K28Q068.datum074.exponent
    Elkies28.K28Q068.datum072.root Elkies28.K28Q068.datum073.root Elkies28.K28Q068.datum074.root
    44689 44690 44691
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum072 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum072 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum072 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum073 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum073 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum073 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum074 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum074 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum074 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44691, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141126) =
      [(44689, 2), (44690, 2), (44691, 2)])

/-- Fully split scalar CSR row 141127, above 542519. -/
theorem row_141127 : ordinaryPi (FullData.A.row (141127 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 542519) := ⟨Elkies28.K28Q068.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141127 : Fin 149155) 542519
    Elkies28.K28Q068.datum076.translatedRoot Elkies28.K28Q068.datum077.translatedRoot Elkies28.K28Q068.datum078.translatedRoot
    Elkies28.K28Q068.datum076.exponent Elkies28.K28Q068.datum077.exponent Elkies28.K28Q068.datum078.exponent
    Elkies28.K28Q068.datum076.root Elkies28.K28Q068.datum077.root Elkies28.K28Q068.datum078.root
    44693 44694 44695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum076 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum076 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum076 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum077 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum077 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum078 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum078 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141127) =
      [(44693, 2), (44694, 2), (44695, 2)])

/-- Fully split scalar CSR row 141128, above 542567. -/
theorem row_141128 : ordinaryPi (FullData.A.row (141128 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 542567) := ⟨Elkies28.K28Q068.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141128 : Fin 149155) 542567
    Elkies28.K28Q068.datum083.translatedRoot Elkies28.K28Q068.datum084.translatedRoot Elkies28.K28Q068.datum085.translatedRoot
    Elkies28.K28Q068.datum083.exponent Elkies28.K28Q068.datum084.exponent Elkies28.K28Q068.datum085.exponent
    Elkies28.K28Q068.datum083.root Elkies28.K28Q068.datum084.root Elkies28.K28Q068.datum085.root
    44700 44701 44702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum083 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum083 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum083 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum084 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum084 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum084 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum085 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum085 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141128) =
      [(44700, 2), (44701, 2), (44702, 2)])

/-- Fully split scalar CSR row 141129, above 542603. -/
theorem row_141129 : ordinaryPi (FullData.A.row (141129 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 542603) := ⟨Elkies28.K28Q068.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141129 : Fin 149155) 542603
    Elkies28.K28Q068.datum089.translatedRoot Elkies28.K28Q068.datum090.translatedRoot Elkies28.K28Q068.datum091.translatedRoot
    Elkies28.K28Q068.datum089.exponent Elkies28.K28Q068.datum090.exponent Elkies28.K28Q068.datum091.exponent
    Elkies28.K28Q068.datum089.root Elkies28.K28Q068.datum090.root Elkies28.K28Q068.datum091.root
    44706 44707 44708
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum089 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum089 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum089 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum090 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum090 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum090 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum091 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum091 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44708, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141129) =
      [(44706, 2), (44707, 2), (44708, 2)])

/-- Fully split scalar CSR row 141130, above 542771. -/
theorem row_141130 : ordinaryPi (FullData.A.row (141130 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 542771) := ⟨Elkies28.K28Q068.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141130 : Fin 149155) 542771
    Elkies28.K28Q068.datum097.translatedRoot Elkies28.K28Q068.datum098.translatedRoot Elkies28.K28Q068.datum099.translatedRoot
    Elkies28.K28Q068.datum097.exponent Elkies28.K28Q068.datum098.exponent Elkies28.K28Q068.datum099.exponent
    Elkies28.K28Q068.datum097.root Elkies28.K28Q068.datum098.root Elkies28.K28Q068.datum099.root
    44714 44715 44716
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum097 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum097 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum097 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum098 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum098 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum098 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum099 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum099 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44716, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141130) =
      [(44714, 2), (44715, 2), (44716, 2)])

/-- Fully split scalar CSR row 141131, above 542783. -/
theorem row_141131 : ordinaryPi (FullData.A.row (141131 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 542783) := ⟨Elkies28.K28Q068.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141131 : Fin 149155) 542783
    Elkies28.K28Q068.datum100.translatedRoot Elkies28.K28Q068.datum101.translatedRoot Elkies28.K28Q068.datum102.translatedRoot
    Elkies28.K28Q068.datum100.exponent Elkies28.K28Q068.datum101.exponent Elkies28.K28Q068.datum102.exponent
    Elkies28.K28Q068.datum100.root Elkies28.K28Q068.datum101.root Elkies28.K28Q068.datum102.root
    44717 44718 44719
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum100 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum100 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum100 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum101 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum101 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum101 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum102 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum102 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum102 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44719, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141131) =
      [(44717, 2), (44718, 2), (44719, 2)])

/-- Fully split scalar CSR row 141132, above 542891. -/
theorem row_141132 : ordinaryPi (FullData.A.row (141132 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 542891) := ⟨Elkies28.K28Q068.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141132 : Fin 149155) 542891
    Elkies28.K28Q068.datum106.translatedRoot Elkies28.K28Q068.datum107.translatedRoot Elkies28.K28Q068.datum108.translatedRoot
    Elkies28.K28Q068.datum106.exponent Elkies28.K28Q068.datum107.exponent Elkies28.K28Q068.datum108.exponent
    Elkies28.K28Q068.datum106.root Elkies28.K28Q068.datum107.root Elkies28.K28Q068.datum108.root
    44723 44724 44725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum106 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum106 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum107 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum107 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum108 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum108 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141132) =
      [(44723, 2), (44724, 2), (44725, 2)])

/-- Fully split scalar CSR row 141133, above 542933. -/
theorem row_141133 : ordinaryPi (FullData.A.row (141133 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 542933) := ⟨Elkies28.K28Q068.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141133 : Fin 149155) 542933
    Elkies28.K28Q068.datum110.translatedRoot Elkies28.K28Q068.datum111.translatedRoot Elkies28.K28Q068.datum112.translatedRoot
    Elkies28.K28Q068.datum110.exponent Elkies28.K28Q068.datum111.exponent Elkies28.K28Q068.datum112.exponent
    Elkies28.K28Q068.datum110.root Elkies28.K28Q068.datum111.root Elkies28.K28Q068.datum112.root
    44727 44728 44729
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum110 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum110 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum110 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum111 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum111 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum111 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum112 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum112 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum112 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44729, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141133) =
      [(44727, 2), (44728, 2), (44729, 2)])

/-- Fully split scalar CSR row 141134, above 543097. -/
theorem row_141134 : ordinaryPi (FullData.A.row (141134 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 543097) := ⟨Elkies28.K28Q068.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141134 : Fin 149155) 543097
    Elkies28.K28Q068.datum120.translatedRoot Elkies28.K28Q068.datum121.translatedRoot Elkies28.K28Q068.datum122.translatedRoot
    Elkies28.K28Q068.datum120.exponent Elkies28.K28Q068.datum121.exponent Elkies28.K28Q068.datum122.exponent
    Elkies28.K28Q068.datum120.root Elkies28.K28Q068.datum121.root Elkies28.K28Q068.datum122.root
    44737 44738 44739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum120 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum120 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum121 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum121 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum121 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum122 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum122 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum122 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141134) =
      [(44737, 2), (44738, 2), (44739, 2)])

/-- Fully split scalar CSR row 141135, above 543113. -/
theorem row_141135 : ordinaryPi (FullData.A.row (141135 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 543113) := ⟨Elkies28.K28Q068.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141135 : Fin 149155) 543113
    Elkies28.K28Q068.datum123.translatedRoot Elkies28.K28Q068.datum124.translatedRoot Elkies28.K28Q068.datum125.translatedRoot
    Elkies28.K28Q068.datum123.exponent Elkies28.K28Q068.datum124.exponent Elkies28.K28Q068.datum125.exponent
    Elkies28.K28Q068.datum123.root Elkies28.K28Q068.datum124.root Elkies28.K28Q068.datum125.root
    44740 44741 44742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum123 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum123 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum123 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum124 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum124 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum124 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum125 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum125 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum125 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141135) =
      [(44740, 2), (44741, 2), (44742, 2)])

/-- Fully split scalar CSR row 141136, above 543139. -/
theorem row_141136 : ordinaryPi (FullData.A.row (141136 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 543139) := ⟨Elkies28.K28Q068.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141136 : Fin 149155) 543139
    Elkies28.K28Q068.datum127.translatedRoot Elkies28.K28Q068.datum128.translatedRoot Elkies28.K28Q068.datum129.translatedRoot
    Elkies28.K28Q068.datum127.exponent Elkies28.K28Q068.datum128.exponent Elkies28.K28Q068.datum129.exponent
    Elkies28.K28Q068.datum127.root Elkies28.K28Q068.datum128.root Elkies28.K28Q068.datum129.root
    44744 44745 44746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum127 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum127 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum127 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum128 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum128 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum128 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum129 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum129 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141136) =
      [(44744, 2), (44745, 2), (44746, 2)])

/-- Fully split scalar CSR row 141137, above 543149. -/
theorem row_141137 : ordinaryPi (FullData.A.row (141137 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 543149) := ⟨Elkies28.K28Q068.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141137 : Fin 149155) 543149
    Elkies28.K28Q068.datum131.translatedRoot Elkies28.K28Q068.datum132.translatedRoot Elkies28.K28Q068.datum133.translatedRoot
    Elkies28.K28Q068.datum131.exponent Elkies28.K28Q068.datum132.exponent Elkies28.K28Q068.datum133.exponent
    Elkies28.K28Q068.datum131.root Elkies28.K28Q068.datum132.root Elkies28.K28Q068.datum133.root
    44748 44749 44750
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum131 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum131 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum132 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum132 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum133 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum133 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum133 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44750, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141137) =
      [(44748, 2), (44749, 2), (44750, 2)])

/-- Fully split scalar CSR row 141138, above 543161. -/
theorem row_141138 : ordinaryPi (FullData.A.row (141138 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 543161) := ⟨Elkies28.K28Q068.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141138 : Fin 149155) 543161
    Elkies28.K28Q068.datum135.translatedRoot Elkies28.K28Q068.datum136.translatedRoot Elkies28.K28Q068.datum137.translatedRoot
    Elkies28.K28Q068.datum135.exponent Elkies28.K28Q068.datum136.exponent Elkies28.K28Q068.datum137.exponent
    Elkies28.K28Q068.datum135.root Elkies28.K28Q068.datum136.root Elkies28.K28Q068.datum137.root
    44752 44753 44754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum135 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum135 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum136 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum136 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum136 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum137 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum137 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum137 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141138) =
      [(44752, 2), (44753, 2), (44754, 2)])

/-- Fully split scalar CSR row 141139, above 543311. -/
theorem row_141139 : ordinaryPi (FullData.A.row (141139 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 543311) := ⟨Elkies28.K28Q068.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141139 : Fin 149155) 543311
    Elkies28.K28Q068.datum148.translatedRoot Elkies28.K28Q068.datum149.translatedRoot Elkies28.K28Q068.datum150.translatedRoot
    Elkies28.K28Q068.datum148.exponent Elkies28.K28Q068.datum149.exponent Elkies28.K28Q068.datum150.exponent
    Elkies28.K28Q068.datum148.root Elkies28.K28Q068.datum149.root Elkies28.K28Q068.datum150.root
    44765 44766 44767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum148 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum148 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum149 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum149 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum150 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum150 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum150 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141139) =
      [(44765, 2), (44766, 2), (44767, 2)])

/-- Fully split scalar CSR row 141140, above 543463. -/
theorem row_141140 : ordinaryPi (FullData.A.row (141140 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 543463) := ⟨Elkies28.K28Q068.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141140 : Fin 149155) 543463
    Elkies28.K28Q068.datum159.translatedRoot Elkies28.K28Q068.datum160.translatedRoot Elkies28.K28Q068.datum161.translatedRoot
    Elkies28.K28Q068.datum159.exponent Elkies28.K28Q068.datum160.exponent Elkies28.K28Q068.datum161.exponent
    Elkies28.K28Q068.datum159.root Elkies28.K28Q068.datum160.root Elkies28.K28Q068.datum161.root
    44776 44777 44778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum159 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum159 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum159 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum160 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum160 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum161 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum161 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141140) =
      [(44776, 2), (44777, 2), (44778, 2)])

/-- Fully split scalar CSR row 141141, above 543503. -/
theorem row_141141 : ordinaryPi (FullData.A.row (141141 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 543503) := ⟨Elkies28.K28Q068.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141141 : Fin 149155) 543503
    Elkies28.K28Q068.datum163.translatedRoot Elkies28.K28Q068.datum164.translatedRoot Elkies28.K28Q068.datum165.translatedRoot
    Elkies28.K28Q068.datum163.exponent Elkies28.K28Q068.datum164.exponent Elkies28.K28Q068.datum165.exponent
    Elkies28.K28Q068.datum163.root Elkies28.K28Q068.datum164.root Elkies28.K28Q068.datum165.root
    44780 44781 44782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum163 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum163 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum163 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum164 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum164 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum164 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum165 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum165 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum165 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141141) =
      [(44780, 2), (44781, 2), (44782, 2)])

/-- Fully split scalar CSR row 141142, above 543539. -/
theorem row_141142 : ordinaryPi (FullData.A.row (141142 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 543539) := ⟨Elkies28.K28Q068.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141142 : Fin 149155) 543539
    Elkies28.K28Q068.datum167.translatedRoot Elkies28.K28Q068.datum168.translatedRoot Elkies28.K28Q068.datum169.translatedRoot
    Elkies28.K28Q068.datum167.exponent Elkies28.K28Q068.datum168.exponent Elkies28.K28Q068.datum169.exponent
    Elkies28.K28Q068.datum167.root Elkies28.K28Q068.datum168.root Elkies28.K28Q068.datum169.root
    44784 44785 44786
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum167 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum167 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum167 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum168 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum168 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum168 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum169 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum169 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum169 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44786, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141142) =
      [(44784, 2), (44785, 2), (44786, 2)])

/-- Fully split scalar CSR row 141143, above 543611. -/
theorem row_141143 : ordinaryPi (FullData.A.row (141143 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 543611) := ⟨Elkies28.K28Q068.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141143 : Fin 149155) 543611
    Elkies28.K28Q068.datum173.translatedRoot Elkies28.K28Q068.datum174.translatedRoot Elkies28.K28Q068.datum175.translatedRoot
    Elkies28.K28Q068.datum173.exponent Elkies28.K28Q068.datum174.exponent Elkies28.K28Q068.datum175.exponent
    Elkies28.K28Q068.datum173.root Elkies28.K28Q068.datum174.root Elkies28.K28Q068.datum175.root
    44790 44791 44792
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum173 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum173 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum173 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum174 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum174 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum174 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum175 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum175 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum175 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44792, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141143) =
      [(44790, 2), (44791, 2), (44792, 2)])

/-- Fully split scalar CSR row 141144, above 543689. -/
theorem row_141144 : ordinaryPi (FullData.A.row (141144 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 543689) := ⟨Elkies28.K28Q068.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141144 : Fin 149155) 543689
    Elkies28.K28Q068.datum178.translatedRoot Elkies28.K28Q068.datum179.translatedRoot Elkies28.K28Q068.datum180.translatedRoot
    Elkies28.K28Q068.datum178.exponent Elkies28.K28Q068.datum179.exponent Elkies28.K28Q068.datum180.exponent
    Elkies28.K28Q068.datum178.root Elkies28.K28Q068.datum179.root Elkies28.K28Q068.datum180.root
    44795 44796 44797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum178 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum178 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum179 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum179 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum180 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum180 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141144) =
      [(44795, 2), (44796, 2), (44797, 2)])

/-- Fully split scalar CSR row 141145, above 543703. -/
theorem row_141145 : ordinaryPi (FullData.A.row (141145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 543703) := ⟨Elkies28.K28Q068.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141145 : Fin 149155) 543703
    Elkies28.K28Q068.datum181.translatedRoot Elkies28.K28Q068.datum182.translatedRoot Elkies28.K28Q068.datum183.translatedRoot
    Elkies28.K28Q068.datum181.exponent Elkies28.K28Q068.datum182.exponent Elkies28.K28Q068.datum183.exponent
    Elkies28.K28Q068.datum181.root Elkies28.K28Q068.datum182.root Elkies28.K28Q068.datum183.root
    44798 44799 44800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum181 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum181 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum181 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum182 ∈ Elkies28.K28C223.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum182 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum182 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum183 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum183 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum183 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141145) =
      [(44798, 2), (44799, 2), (44800, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
